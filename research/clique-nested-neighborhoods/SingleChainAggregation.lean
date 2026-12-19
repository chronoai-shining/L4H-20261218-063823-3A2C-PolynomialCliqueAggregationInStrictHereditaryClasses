import MonotoneCliqueContainers

namespace CliqueAggregation

/-- A co-bipartite graph with nested cross-neighborhoods has a bounded-size
positive-tolerance clique aggregator, independent of the graph order. -/
theorem single_chain_containers {n : ℕ} (G : SimpleGraph (Fin n))
    (L R : Finset (Fin n)) (apart : Disjoint L R) (vertices : L ∪ R = Finset.univ)
    (leftClique : G.IsClique (L : Set (Fin n))) (rightClique : G.IsClique (R : Set (Fin n)))
    (nested : ∀ u ∈ L, ∀ v ∈ L,
      (∀ w ∈ R, G.Adj u w → G.Adj v w) ∨ (∀ w ∈ R, G.Adj v w → G.Adj u w))
    {B : ℕ} (positive : 0 < B) :
    ∃ F : Finset (Finset (Fin n)), F.card ≤ B ^ 2 + 2 ∧
      (∀ X ∈ F, (1 - 4 / (B : ℝ)) * (X.card.choose 2 : ℝ) ≤
        ((G.induce (X : Set (Fin n))).edgeSet.ncard : ℝ)) ∧
      (∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∃ X ∈ F, K ⊆ X) := by
  classical
  let right : Option {v // v ∈ L} → Finset (Fin n)
    | none => R
    | some u => R.filter fun v => G.Adj u.val v
  let left (i : Option {v // v ∈ L}) := L.filter fun u => ∀ v ∈ right i, G.Adj u v
  have rightSub (i : Option {v // v ∈ L}) : right i ⊆ R := by
    cases i
    · exact Finset.Subset.refl _
    · exact Finset.filter_subset _ _
  have rightChain (i j) : right i ⊆ right j ∨ right j ⊆ right i := by
    cases i with
    | none => exact Or.inr (rightSub j)
    | some a =>
      cases j with
      | none => exact Or.inl (rightSub (some a))
      | some b =>
        rcases nested a.val a.property b.val b.property with ab | ba
        · left
          intro v hv
          obtain ⟨hvR, adj⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hvR, ab v hvR adj⟩
        · right
          intro v hv
          obtain ⟨hvR, adj⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hvR, ba v hvR adj⟩
  have leftOrder {i j} (sub : right i ⊆ right j) : left j ⊆ left i := by
    intro u hu
    obtain ⟨huL, good⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huL, fun v hv => good v (sub hv)⟩
  have leftChain (i j) : left i ⊆ left j ∨ left j ⊆ left i :=
    (rightChain i j).elim (fun h => Or.inr (leftOrder h)) (fun h => Or.inl (leftOrder h))
  have clique (i) : G.IsClique ((left i ∪ right i : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv ne
    rcases Finset.mem_union.mp hu with hlu | hru <;> rcases Finset.mem_union.mp hv with hlv | hrv
    · exact leftClique (Finset.mem_filter.mp hlu).1 (Finset.mem_filter.mp hlv).1 ne
    · exact (Finset.mem_filter.mp hlu).2 v hrv
    · exact ((Finset.mem_filter.mp hlv).2 u hru).symm
    · exact rightClique (rightSub i hru) (rightSub i hrv) ne
  obtain ⟨F, count, dense, containers⟩ := monotone_cliques_containers L R apart
    leftClique left right (fun i => Finset.filter_subset _ _) rightSub leftChain rightChain clique positive
  refine ⟨F, count, dense, ?_⟩
  intro K hK
  have split (u) : u ∈ L ∪ R := by rw [vertices]; exact Finset.mem_univ u
  suffices ∃ i, K ⊆ left i ∪ right i by
    obtain ⟨i, sub⟩ := this
    obtain ⟨X, hX, cover⟩ := containers i
    exact ⟨X, hX, sub.trans cover⟩
  by_cases hit : (K ∩ L).Nonempty
  · let candidates : Finset {v // v ∈ L} := Finset.univ.filter fun v => v.val ∈ K
    have ne : candidates.Nonempty := by
      obtain ⟨u, hu⟩ := hit
      obtain ⟨huK, huL⟩ := Finset.mem_inter.mp hu
      exact ⟨⟨u, huL⟩, by simp [candidates, huK]⟩
    obtain ⟨a, ha, minimal⟩ := candidates.exists_min_image (fun a => (right (some a)).card) ne
    have haK : a.val ∈ K := (Finset.mem_filter.mp ha).2
    refine ⟨some a, fun u hu => ?_⟩
    rcases Finset.mem_union.mp (split u) with hL | hR
    · let uL : {v // v ∈ L} := ⟨u, hL⟩
      have subs : right (some a) ⊆ right (some uL) := by
        rcases rightChain (some a) (some uL) with sub | sub
        · exact sub
        · have inCandidates : uL ∈ candidates := by simp [candidates, uL, hu]
          exact (Finset.eq_of_subset_of_card_le sub (minimal uL inCandidates)).symm.subset
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hL, fun v hv => (Finset.mem_filter.mp (subs hv)).2⟩)
    · have distinct : a.val ≠ u := by
        intro eq
        exact (Finset.disjoint_left.mp apart a.property) (eq ▸ hR)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, hK haK hu distinct⟩)
  · refine ⟨none, fun u hu => Finset.mem_union_right _ ?_⟩
    change u ∈ R
    rcases Finset.mem_union.mp (split u) with hL | hR
    · exact False.elim (hit ⟨u, Finset.mem_inter.mpr ⟨hu, hL⟩⟩)
    · exact hR

theorem single_chain_aggregation_at_tolerance {n : ℕ} (G : SimpleGraph (Fin n))
    (L R : Finset (Fin n)) (apart : Disjoint L R) (vertices : L ∪ R = Finset.univ)
    (leftClique : G.IsClique (L : Set (Fin n))) (rightClique : G.IsClique (R : Set (Fin n)))
    (nested : ∀ u ∈ L, ∀ v ∈ L,
      (∀ w ∈ R, G.Adj u w → G.Adj v w) ∨ (∀ w ∈ R, G.Adj v w → G.Adj u w))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Finset (Fin n)), F.card ≤ (⌈4 / ε⌉₊ : ℕ) ^ 2 + 2 ∧
      (∀ X ∈ F, (1 - ε) * (X.card.choose 2 : ℝ) ≤
        ((G.induce (X : Set (Fin n))).edgeSet.ncard : ℝ)) ∧
      (∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∃ X ∈ F, K ⊆ X) := by
  let B := ⌈4 / ε⌉₊
  have posReal : (0 : ℝ) < B := (div_pos (by norm_num) hε).trans_le (Nat.le_ceil _)
  have pos : 0 < B := by exact_mod_cast posReal
  obtain ⟨F, size, dense, cover⟩ :=
    single_chain_containers G L R apart vertices leftClique rightClique nested pos
  refine ⟨F, size, fun X hX => ?_, cover⟩
  have tol : 4 / (B : ℝ) ≤ ε := by
    apply (div_le_iff₀ posReal).mpr
    have raw := (div_le_iff₀ hε).mp (Nat.le_ceil (4 / ε))
    simpa [mul_comm] using raw
  exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (dense X hX)

end CliqueAggregation

#print axioms CliqueAggregation.single_chain_aggregation_at_tolerance
