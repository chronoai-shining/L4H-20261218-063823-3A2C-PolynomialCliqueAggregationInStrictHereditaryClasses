import Mathlib

namespace CliqueAggregation

variable {n q : ℕ} (G : SimpleGraph (Fin n))

private noncomputable def rightNeighbors (R : Finset (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact R.filter (fun w => G.Adj v w)

private noncomputable def commonRight (R : Finset (Fin n)) (choice : Fin q → Option (Fin n)) :
    Finset (Fin n) := by
  classical
  exact R.filter fun w => ∀ i v, choice i = some v → G.Adj v w

private noncomputable def container (L R : Finset (Fin n)) (choice : Fin q → Option (Fin n)) :
    Finset (Fin n) := by
  classical
  exact (L.filter fun v => ∀ w ∈ commonRight G R choice, G.Adj v w) ∪ commonRight G R choice

private theorem container_isClique {L R : Finset (Fin n)}
    (leftClique : G.IsClique (L : Set (Fin n))) (rightClique : G.IsClique (R : Set (Fin n)))
    (choice : Fin q → Option (Fin n)) :
    G.IsClique (container G L R choice : Set (Fin n)) := by
  classical
  intro u hu v hv ne
  change u ∈ container G L R choice at hu
  change v ∈ container G L R choice at hv
  rcases Finset.mem_union.mp hu with hlu | hru
  · rcases Finset.mem_union.mp hv with hlv | hrv
    · exact leftClique (Finset.mem_filter.mp hlu).1 (Finset.mem_filter.mp hlv).1 ne
    · exact (Finset.mem_filter.mp hlu).2 v hrv
  · rcases Finset.mem_union.mp hv with hlv | hrv
    · exact ((Finset.mem_filter.mp hlv).2 u hru).symm
    · exact rightClique (Finset.mem_filter.mp hru).1 (Finset.mem_filter.mp hrv).1 ne

/-- A partition into two cliques with q chains of nested cross-neighborhoods
on the left has at most (n+1)^q clique containers. -/
theorem exact_containers_of_nested_cross_neighborhoods
    (L R : Finset (Fin n)) (disjoint : Disjoint L R) (cover : L ∪ R = Finset.univ)
    (leftClique : G.IsClique (L : Set (Fin n))) (rightClique : G.IsClique (R : Set (Fin n)))
    (chain : Fin n → Fin q)
    (nested : ∀ u ∈ L, ∀ v ∈ L, chain u = chain v →
      (∀ w ∈ R, G.Adj u w → G.Adj v w) ∨ (∀ w ∈ R, G.Adj v w → G.Adj u w)) :
    ∃ F : Finset (Finset (Fin n)), F.card ≤ (n + 1) ^ q ∧
      (∀ X ∈ F, G.IsClique (X : Set (Fin n))) ∧
      (∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∃ X ∈ F, K ⊆ X) := by
  classical
  let F := (Finset.univ : Finset (Fin q → Option (Fin n))).image (container G L R)
  refine ⟨F, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro X hX
    obtain ⟨choice, _, rfl⟩ := Finset.mem_image.mp hX
    exact container_isClique G leftClique rightClique choice
  · intro K hK
    let bucket (i : Fin q) := (K ∩ L).filter fun v => chain v = i
    have selectors (i : Fin q) : ∃ selected : Option (Fin n),
        (∀ u, selected = some u → u ∈ bucket i) ∧
        (∀ v ∈ bucket i, ∃ u, selected = some u ∧
          rightNeighbors G R u ⊆ rightNeighbors G R v) := by
      by_cases present : (bucket i).Nonempty
      · obtain ⟨u, hu, minCard⟩ :=
          (bucket i).exists_min_image (fun v => (rightNeighbors G R v).card) present
        refine ⟨some u, ?_, fun v hv => ⟨u, rfl, ?_⟩⟩
        · intro v equal
          simpa using (Option.some.inj equal) ▸ hu
        · obtain ⟨huL, huchain⟩ := Finset.mem_filter.mp hu
          obtain ⟨hvL, hvchain⟩ := Finset.mem_filter.mp hv
          have comparison := nested u (Finset.mem_inter.mp huL).2 v (Finset.mem_inter.mp hvL).2
            (huchain.trans hvchain.symm)
          rcases comparison with forward | backward
          · intro w hw
            obtain ⟨hwR, hadj⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hwR, forward w hwR hadj⟩
          · have sub : rightNeighbors G R v ⊆ rightNeighbors G R u := by
              intro w hw
              obtain ⟨hwR, hadj⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_filter.mpr ⟨hwR, backward w hwR hadj⟩
            exact (Finset.eq_of_subset_of_card_le sub (minCard v hv)).symm.subset
      · exact ⟨none, by simp, fun v hv => False.elim (present ⟨v, hv⟩)⟩
    choose pick pickMember pickSmall using selectors
    refine ⟨container G L R pick, Finset.mem_image.mpr ⟨pick, Finset.mem_univ _, rfl⟩, ?_⟩
    intro v hvK
    have hv : v ∈ L ∪ R := cover ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hvL | hvR
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvL, fun w hw => ?_⟩)
      have hbucket : v ∈ bucket (chain v) := by simp [bucket, hvK, hvL]
      obtain ⟨u, selected, subset⟩ := pickSmall (chain v) v hbucket
      obtain ⟨hwR, hwCommon⟩ := Finset.mem_filter.mp hw
      have wNeighbor : w ∈ rightNeighbors G R u :=
        Finset.mem_filter.mpr ⟨hwR, hwCommon (chain v) u selected⟩
      exact (Finset.mem_filter.mp (subset wNeighbor)).2
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, fun i u selected => ?_⟩)
      have hu := (Finset.mem_inter.mp (Finset.mem_filter.mp (pickMember i u selected)).1)
      have ne : u ≠ v := by
        intro equal
        exact Finset.disjoint_left.mp disjoint hu.2 (equal ▸ hvR)
      exact hK hu.1 hvK ne

theorem nested_cross_neighborhoods_aggregate
    (L R : Finset (Fin n)) (disjoint : Disjoint L R) (cover : L ∪ R = Finset.univ)
    (leftClique : G.IsClique (L : Set (Fin n))) (rightClique : G.IsClique (R : Set (Fin n)))
    (chain : Fin n → Fin q)
    (nested : ∀ u ∈ L, ∀ v ∈ L, chain u = chain v →
      (∀ w ∈ R, G.Adj u w → G.Adj v w) ∨ (∀ w ∈ R, G.Adj v w → G.Adj u w))
    {ε : ℝ} (nonnegative : 0 ≤ ε) :
    ∃ F : Finset (Finset (Fin n)), F.card ≤ (n + 1) ^ q ∧
      (∀ X ∈ F, (1 - ε) * (Nat.choose X.card 2 : ℝ) ≤
        ((G.induce (X : Set (Fin n))).edgeSet.ncard : ℝ)) ∧
      (∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∃ X ∈ F, K ⊆ X) := by
  classical
  obtain ⟨F, size, cliques, covers⟩ :=
    exact_containers_of_nested_cross_neighborhoods G L R disjoint cover
      leftClique rightClique chain nested
  refine ⟨F, size, fun X hX => ?_, covers⟩
  rw [(SimpleGraph.induce_eq_top.mpr (cliques X hX))]
  have count : (⊤ : SimpleGraph (X : Set (Fin n))).edgeSet.ncard = X.card.choose 2 := by
    simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_coe,
      Set.ncard_coe_finset] using
      (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := {v // v ∈ (X : Set (Fin n))}))
  rw [count]
  nlinarith [mul_nonneg nonnegative (show 0 ≤ (X.card.choose 2 : ℝ) by positivity)]

end CliqueAggregation

#print axioms CliqueAggregation.nested_cross_neighborhoods_aggregate
