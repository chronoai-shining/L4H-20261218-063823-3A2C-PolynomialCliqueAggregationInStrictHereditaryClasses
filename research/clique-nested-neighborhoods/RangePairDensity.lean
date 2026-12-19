import NestedRangeGrid

namespace CliqueAggregation

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

noncomputable def supportingLeft (L A : Finset V) : Finset V := by
  classical
  exact L.filter fun u => ∀ v ∈ A, G.Adj u v

omit [DecidableEq V] in
theorem mem_supportingLeft {L A : Finset V} {u : V} :
    u ∈ supportingLeft G L A ↔ u ∈ L ∧ ∀ v ∈ A, G.Adj u v := by
  classical
  exact Finset.mem_filter

omit [DecidableEq V] in
theorem supportingLeft_subset (L A : Finset V) : supportingLeft G L A ⊆ L :=
  fun _ h => ((mem_supportingLeft G).mp h).1

private theorem supporting_clique {L R A : Finset V}
    (leftClique : G.IsClique (L : Set V)) (rightClique : G.IsClique (R : Set V))
    (sub : A ⊆ R) :
    G.IsClique ((supportingLeft G L A ∪ A : Finset V) : Set V) := by
  intro u hu v hv ne
  rcases Finset.mem_union.mp hu with hlu | hru <;> rcases Finset.mem_union.mp hv with hlv | hrv
  · exact leftClique (supportingLeft_subset G _ _ hlu) (supportingLeft_subset G _ _ hlv) ne
  · exact ((mem_supportingLeft G).mp hlu).2 v hrv
  · exact (((mem_supportingLeft G).mp hlv).2 u hru).symm
  · exact rightClique (sub hru) (sub hrv) ne

theorem dense_container_of_range_pair {L R A U : Finset V} (apart : Disjoint L R)
    (leftClique : G.IsClique (L : Set V)) (rightClique : G.IsClique (R : Set V))
    (sub : A ⊆ U) (rightSub : U ⊆ R) {B : ℕ} (positive : 0 < B)
    (small : (U.card - A.card) * (2 * B ^ 2) ≤ L.card) :
    ∃ X : Finset V, supportingLeft G L A ∪ U ⊆ X ∧
      (1 - 4 / (B : ℝ)) * (X.card.choose 2 : ℝ) ≤
        ((G.induce (X : Set V)).edgeSet.ncard : ℝ) := by
  let gap := U.card - A.card
  have cardLe := Finset.card_le_card sub
  have factor : 0 < 2 * B := by omega
  have gapLe : gap * B * (2 * B) ≤ L.card := by
    convert small using 1
    ring
  by_cases large : L.card ≤ A.card * (2 * B)
  · let X := supportingLeft G L A ∪ U
    let K := supportingLeft G L A ∪ A
    refine ⟨X, Finset.Subset.refl _, ?_⟩
    have kClique := supporting_clique G leftClique rightClique (sub.trans rightSub)
    have incl : K ⊆ X := Finset.union_subset_union (Finset.Subset.refl _) sub
    apply dense_of_clique_budget positive kClique incl
    have disjointY (s : Finset V) (hs : s ⊆ R) : Disjoint (supportingLeft G L A) s :=
      apart.mono (supportingLeft_subset G L A) hs
    have gapEq : X.card - K.card = gap := by
      simp [X, K, gap, Finset.card_union_of_disjoint (disjointY U rightSub),
        Finset.card_union_of_disjoint (disjointY A (sub.trans rightSub))]
      omega
    rw [gapEq]
    exact (Nat.le_of_mul_le_mul_right (gapLe.trans large) factor).trans
      (Finset.card_le_card (Finset.subset_union_right))
  · let X := L ∪ U
    refine ⟨X, Finset.union_subset_union (supportingLeft_subset G L A) (Finset.Subset.refl _), ?_⟩
    apply dense_of_clique_budget positive leftClique Finset.subset_union_left
    have leftSub := apart.mono_right rightSub
    rw [Finset.card_union_of_disjoint leftSub, Nat.add_sub_cancel_left]
    have twiceGap : gap * B * 2 ≤ L.card := by
      have h := Nat.mul_le_mul_left (gap * B) (show 2 ≤ 2 * B by omega)
      exact h.trans gapLe
    have twiceCore : A.card * B * 2 ≤ L.card := by
      have h : A.card * (2 * B) ≤ L.card := le_of_not_ge large
      convert h using 1
      ring
    have split : U.card = A.card + gap := by dsimp [gap]; omega
    rw [split, Nat.add_mul]
    omega

end CliqueAggregation

#print axioms CliqueAggregation.dense_container_of_range_pair
