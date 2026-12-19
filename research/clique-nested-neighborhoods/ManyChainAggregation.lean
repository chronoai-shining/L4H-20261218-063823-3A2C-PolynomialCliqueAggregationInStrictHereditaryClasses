import RangePairDensity

namespace CliqueAggregation


private theorem grid_error_budget {B q R L M : ℕ} (positive : 0 < B)
    (sizes : R ≤ B * L) (gap : M ≤ q * (R / (2 * B ^ 3 * (q + 1)))) :
    M * (2 * B ^ 2) ≤ L := by
  let D := 2 * B ^ 3 * (q + 1)
  have left := Nat.mul_le_mul_right (2 * B ^ 3) gap
  have extra : q * (2 * B ^ 3) ≤ (q + 1) * (2 * B ^ 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have packed : M * (2 * B ^ 3) ≤ R := by
    calc
      _ ≤ (q * (R / D)) * (2 * B ^ 3) := left
      _ = (R / D) * (q * (2 * B ^ 3)) := by ring
      _ ≤ (R / D) * ((q + 1) * (2 * B ^ 3)) := Nat.mul_le_mul_left _ extra
      _ = (R / D) * D := by dsimp [D]; ring
      _ ≤ R := Nat.div_mul_le_self _ _
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    B * (M * (2 * B ^ 2)) = M * (2 * B ^ 3) := by ring
    _ ≤ B * L := packed.trans sizes

/-- A fixed number of inclusion chains of cross-neighborhoods gives a
graph-order-independent number of containers at every positive tolerance. -/
theorem bounded_containers_of_nested_cross_neighborhoods {n q B : ℕ}
    (G : SimpleGraph (Fin n)) (L R : Finset (Fin n))
    (apart : Disjoint L R) (vertices : L ∪ R = Finset.univ)
    (leftClique : G.IsClique (L : Set (Fin n))) (rightClique : G.IsClique (R : Set (Fin n)))
    (chain : Fin n → Fin q)
    (nested : ∀ u ∈ L, ∀ v ∈ L, chain u = chain v →
      (∀ w ∈ R, G.Adj u w → G.Adj v w) ∨ (∀ w ∈ R, G.Adj v w → G.Adj u w))
    (positive : 0 < B) :
    ∃ F : Finset (Finset (Fin n)), F.card ≤ (2 * B ^ 3 * (q + 1) + 1) ^ q ∧
      (∀ X ∈ F, (1 - 4 / (B : ℝ)) * (X.card.choose 2 : ℝ) ≤
        ((G.induce (X : Set (Fin n))).edgeSet.ncard : ℝ)) ∧
      (∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∃ X ∈ F, K ⊆ X) := by
  classical
  by_cases muchRight : L.card * B ≤ R.card
  · use {L ∪ R}
    have edgeDensity := dense_of_clique_budget positive rightClique
      (Finset.subset_union_right (s₁ := L) (s₂ := R)) (by
        rw [Finset.card_union_of_disjoint apart, Nat.add_sub_cancel_right]
        exact muchRight)
    refine ⟨by simpa using (Nat.one_le_pow q _ (by positivity)), ?_, ?_⟩
    · simpa using edgeDensity
    · intro K _
      exact ⟨L ∪ R, by simp, vertices.symm ▸ Finset.subset_univ K⟩
  let values (j : Fin q) : Option (Fin n) → Finset (Fin n)
    | none => R
    | some v => if v ∈ L ∧ chain v = j then R.filter (fun w => G.Adj v w) else R
  have sub (j i) : values j i ⊆ R := by
    cases i with
    | none => exact Finset.Subset.refl _
    | some i => by_cases h : i ∈ L ∧ chain i = j <;> simp [values, h, Finset.filter_subset]
  have order (j a b) : values j a ⊆ values j b ∨ values j b ⊆ values j a := by
    cases a with
    | none => exact Or.inr (sub j b)
    | some u =>
      cases b with
      | none => exact Or.inl (sub j (some u))
      | some v =>
        by_cases hu : u ∈ L ∧ chain u = j
        · by_cases hv : v ∈ L ∧ chain v = j
          · simp only [values, hu, hv]
            exact (nested u hu.1 v hv.1 (hu.2.trans hv.2.symm)).imp
              (fun h w hw => let ⟨hwR, hadj⟩ := Finset.mem_filter.mp hw
                Finset.mem_filter.mpr ⟨hwR, h w hwR hadj⟩)
              (fun h w hw => let ⟨hwR, hadj⟩ := Finset.mem_filter.mp hw
                Finset.mem_filter.mpr ⟨hwR, h w hwR hadj⟩)
          · exact Or.inl (by simpa [values, hv] using sub j (some u))
        · exact Or.inr (by simpa [values, hu] using sub j (some v))
  let D := 2 * B ^ 3 * (q + 1)
  obtain ⟨grid, gridCount, gridProperties, coverRanges⟩ :=
    nested_common_range_grid (D := D) (by dsimp [D]; positivity) R values sub order
  have dense (P : ↥grid) :
      ∃ X : Finset (Fin n), supportingLeft G L P.val.1 ∪ P.val.2 ⊆ X ∧
        (1 - 4 / (B : ℝ)) * (X.card.choose 2 : ℝ) ≤
          ((G.induce (X : Set (Fin n))).edgeSet.ncard : ℝ) := by
    obtain ⟨subset, upper, gap⟩ := gridProperties P.val P.property
    have sizes : R.card ≤ B * L.card := by rw [Nat.mul_comm]; omega
    exact dense_container_of_range_pair G apart leftClique rightClique subset upper positive
      (grid_error_budget positive sizes gap)
  choose X includes using dense
  let F := (Finset.univ : Finset ↥grid).image X
  refine ⟨F, Finset.card_image_le.trans (by simpa [D] using gridCount), ?_, ?_⟩
  · intro Y hY
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hY
    exact (includes P).2
  · intro K clique
    let bucket (j : Fin q) := (K ∩ L).filter fun v => chain v = j
    have selectors (j : Fin q) : ∃ choice : Option (Fin n),
        (∀ r ∈ K, r ∈ R → r ∈ values j choice) ∧
        (∀ u ∈ K, u ∈ L → chain u = j → ∀ v ∈ values j choice, G.Adj u v) := by
      by_cases populated : (bucket j).Nonempty
      · obtain ⟨v, hv, least⟩ := (bucket j).exists_min_image
          (fun u => (values j (some u)).card) populated
        obtain ⟨hvKL, hvJ⟩ := Finset.mem_filter.mp hv
        obtain ⟨hvK, hvL⟩ := Finset.mem_inter.mp hvKL
        refine ⟨some v, ?_, ?_⟩
        · intro w hwK hwR
          have diff : v ≠ w := fun eq => Finset.disjoint_left.mp apart hvL (eq ▸ hwR)
          simpa [values, hvL, hvJ, hwR] using clique hvK hwK diff
        · intro u huK huL huJ w hw
          have mem : u ∈ bucket j := by simp [bucket, huK, huL, huJ]
          have sub' : values j (some v) ⊆ values j (some u) := by
            rcases order j (some v) (some u) with yes | no
            · exact yes
            · exact (Finset.eq_of_subset_of_card_le no (least u mem)).symm.subset
          simpa [values, huL, huJ] using (Finset.mem_filter.mp (show w ∈
            R.filter (fun z => G.Adj u z) by simpa [values, huL, huJ] using sub' hw)).2
      · exact ⟨none, fun _ _ h => h, fun u huK huL huJ _ _ =>
          False.elim (populated ⟨u, by simp [bucket, huK, huL, huJ]⟩)⟩
    choose select coverRight coverLeft using selectors
    obtain ⟨pair, inGrid, lower, upper⟩ := coverRanges select
    let P : ↥grid := ⟨pair, inGrid⟩
    refine ⟨X P, Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩, ?_⟩
    intro v hv
    have all : v ∈ L ∪ R := vertices.symm ▸ Finset.mem_univ v
    apply (includes P).1
    rcases Finset.mem_union.mp all with hL | hR
    · apply Finset.mem_union_left _
      exact (mem_supportingLeft G).mpr ⟨hL, fun w hw =>
        coverLeft (chain v) v hv hL rfl w ((mem_commonRange.mp (lower hw)).2 _)⟩
    · apply Finset.mem_union_right _
      exact upper (mem_commonRange.mpr ⟨hR, fun j => coverRight j v hv hR⟩)

theorem many_chain_aggregation_at_tolerance {n q : ℕ} (G : SimpleGraph (Fin n))
    (L R : Finset (Fin n)) (apart : Disjoint L R) (vertices : L ∪ R = Finset.univ)
    (leftClique : G.IsClique (L : Set (Fin n))) (rightClique : G.IsClique (R : Set (Fin n)))
    (chain : Fin n → Fin q)
    (nested : ∀ u ∈ L, ∀ v ∈ L, chain u = chain v →
      (∀ w ∈ R, G.Adj u w → G.Adj v w) ∨ (∀ w ∈ R, G.Adj v w → G.Adj u w))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Finset (Fin n)), F.card ≤ (2 * (⌈4 / ε⌉₊ : ℕ) ^ 3 * (q + 1) + 1) ^ q ∧
      (∀ X ∈ F, (1 - ε) * (X.card.choose 2 : ℝ) ≤
        ((G.induce (X : Set (Fin n))).edgeSet.ncard : ℝ)) ∧
      (∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∃ X ∈ F, K ⊆ X) := by
  let B := ⌈4 / ε⌉₊
  have posReal : (0 : ℝ) < B := (div_pos (by norm_num) hε).trans_le (Nat.le_ceil _)
  have pos : 0 < B := by exact_mod_cast posReal
  obtain ⟨F, size, dense, cover⟩ :=
    bounded_containers_of_nested_cross_neighborhoods G L R apart vertices leftClique rightClique chain nested pos
  refine ⟨F, size, fun X hX => ?_, cover⟩
  have tol : 4 / (B : ℝ) ≤ ε := by
    apply (div_le_iff₀ posReal).mpr
    have raw := (div_le_iff₀ hε).mp (Nat.le_ceil (4 / ε))
    simpa [mul_comm] using raw
  exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (dense X hX)

end CliqueAggregation

#print axioms CliqueAggregation.bounded_containers_of_nested_cross_neighborhoods
#print axioms CliqueAggregation.many_chain_aggregation_at_tolerance
