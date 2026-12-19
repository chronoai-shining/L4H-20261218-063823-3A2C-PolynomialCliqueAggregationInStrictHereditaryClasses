import CliqueDensityBudget

namespace CliqueAggregation

variable {V I : Type*} [Fintype I] {G : SimpleGraph V}

omit [Fintype I] in
private theorem exists_contains_all {S : Finset I} (ne : S.Nonempty) (side : I → Finset V)
    (chain : ∀ i j, side i ⊆ side j ∨ side j ⊆ side i) :
    ∃ i ∈ S, ∀ j ∈ S, side j ⊆ side i := by
  obtain ⟨i, hi, largest⟩ := S.exists_max_image (fun j => (side j).card) ne
  refine ⟨i, hi, fun j hj => ?_⟩
  rcases chain j i with sub | sub
  · exact sub
  · exact (Finset.eq_of_subset_of_card_le sub (largest j hj)).symm.subset

private theorem same_bin_close {a b step : ℕ} (positive : 0 < step)
    (same : a / step = b / step) : a - b < step := by
  have A := Nat.div_add_mod a step
  have B := Nat.div_add_mod b step
  have ra := Nat.mod_lt a positive
  have rb := Nat.mod_lt b positive
  rw [same] at A
  omega

/-- A family of cliques with both sides nested has an order-independent
aggregation bound at any fixed positive tolerance. -/
theorem monotone_cliques_containers [DecidableEq V] (L R : Finset V) (partition : Disjoint L R)
    (leftClique : G.IsClique (L : Set V))
    (left right : I → Finset V)
    (leftSub : ∀ i, left i ⊆ L) (rightSub : ∀ i, right i ⊆ R)
    (leftChain : ∀ i j, left i ⊆ left j ∨ left j ⊆ left i)
    (rightChain : ∀ i j, right i ⊆ right j ∨ right j ⊆ right i)
    (clique : ∀ i, G.IsClique ((left i ∪ right i : Finset V) : Set V))
    {B : ℕ} (positive : 0 < B) :
    ∃ F : Finset (Finset V), F.card ≤ B ^ 2 + 2 ∧
      (∀ X ∈ F, (1 - 4 / (B : ℝ)) * (X.card.choose 2 : ℝ) ≤
        ((G.induce (X : Set V)).edgeSet.ncard : ℝ)) ∧
      (∀ i, ∃ X ∈ F, left i ∪ right i ⊆ X) := by
  classical
  let step := L.card / (B ^ 2) + 1
  have stepPos : 0 < step := by simp [step]
  have Bsq : 0 < B ^ 2 := pow_pos positive _
  have indices (i : I) : (left i).card / step < B ^ 2 + 1 := by
    apply (Nat.div_lt_iff_lt_mul stepPos).2
    have mod := Nat.mod_lt L.card Bsq
    have eq := Nat.div_add_mod L.card (B ^ 2)
    have bound := Finset.card_le_card (leftSub i)
    have goal : L.card < step * (B ^ 2 + 1) := by
      calc
        L.card < step * B ^ 2 := by
          dsimp only [step]
          rw [Nat.add_mul, one_mul, Nat.mul_comm (L.card / B ^ 2)]
          omega
        _ ≤ step * (B ^ 2 + 1) := Nat.mul_le_mul_left _ (by omega)
    calc
      (left i).card ≤ L.card := bound
      _ < step * (B ^ 2 + 1) := goal
      _ = _ := Nat.mul_comm _ _
  let code (i : I) : Option (Fin (B ^ 2 + 1)) :=
    if (right i).card ≤ L.card / B then none
    else some ⟨(left i).card / step, indices i⟩
  let bucket (c : Option (Fin (B ^ 2 + 1))) := (Finset.univ : Finset I).filter (fun i => code i = c)
  let dense (X : Finset V) : Prop :=
    (1 - 4 / (B : ℝ)) * (X.card.choose 2 : ℝ) ≤
      ((G.induce (X : Set V)).edgeSet.ncard : ℝ)
  have across (i j : I) : Disjoint (left i) (right j) :=
    partition.mono (leftSub i) (rightSub j)
  have candidate (c : Option (Fin (B ^ 2 + 1))) :
      ∃ X : Finset V, dense X ∧ ∀ i ∈ bucket c, left i ∪ right i ⊆ X := by
    by_cases nonempty : (bucket c).Nonempty
    · obtain ⟨j, hj, rightMax⟩ := exists_contains_all nonempty right rightChain
      cases c with
      | none =>
        refine ⟨L ∪ right j, ?_, ?_⟩
        · apply dense_of_clique_budget positive leftClique (Finset.subset_union_left)
          rw [Finset.card_union_of_disjoint (partition.mono_right (rightSub j))]
          have hcode : code j = none := (Finset.mem_filter.mp hj).2
          have early : (right j).card ≤ L.card / B := by
            by_contra! later
            simp [code, not_le.mpr later] at hcode
          have le : (right j).card * B ≤ L.card :=
            (Nat.mul_le_mul_right B early).trans (Nat.div_mul_le_self _ _)
          simpa using le
        · exact fun i hi => Finset.union_subset_union (leftSub i) (rightMax i hi)
      | some c =>
        obtain ⟨k, hk, leftMax⟩ := exists_contains_all nonempty left leftChain
        refine ⟨left k ∪ right j, ?_, ?_⟩
        · apply dense_of_clique_budget positive (clique j)
            (Finset.union_subset_union (leftMax j hj) (Finset.Subset.refl _))
          rw [Finset.card_union_of_disjoint (across k j), Finset.card_union_of_disjoint (across j j)]
          have codeEq (i : I) (hi : i ∈ bucket (some c)) :
              L.card / B < (right i).card ∧ (left i).card / step = c.val := by
            have hcode : code i = some c := (Finset.mem_filter.mp hi).2
            by_cases early : (right i).card ≤ L.card / B
            · simp [code, early] at hcode
            · exact ⟨Nat.lt_of_not_ge early,
                congrArg Fin.val (Option.some.inj (by simpa [code, early] using hcode))⟩
          have same : (left k).card / step = (left j).card / step :=
            (codeEq k hk).2.trans (codeEq j hj).2.symm
          have diff := same_bin_close stepPos same
          have byRight : L.card / B < (right j).card := (codeEq j hj).1
          have boundSmall : ((left k).card - (left j).card) * B ≤ L.card / B := by
            apply (Nat.le_div_iff_mul_le positive).mpr
            have product := Nat.mul_le_mul_right (B ^ 2)
              (show (left k).card - (left j).card ≤ L.card / B ^ 2 by dsimp [step] at diff; omega)
            simpa only [pow_two, Nat.mul_assoc] using (product.trans (Nat.div_mul_le_self _ _))
          have gap : (left k).card + (right j).card -
              ((left j).card + (right j).card) = (left k).card - (left j).card := by omega
          rw [gap]
          omega
        · exact fun i hi => Finset.union_subset_union (leftMax i hi) (rightMax i hi)
    · refine ⟨∅, ?_, fun i hi => False.elim (nonempty ⟨i, hi⟩)⟩
      simp [dense]
  choose X facts using candidate
  let F := (Finset.univ : Finset (Option (Fin (B ^ 2 + 1)))).image X
  refine ⟨F, Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · intro Y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    exact (facts c).1
  · intro i
    refine ⟨X (code i), Finset.mem_image.mpr ⟨code i, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (facts (code i)).2 i (by simp [bucket])

end CliqueAggregation

#print axioms CliqueAggregation.monotone_cliques_containers
