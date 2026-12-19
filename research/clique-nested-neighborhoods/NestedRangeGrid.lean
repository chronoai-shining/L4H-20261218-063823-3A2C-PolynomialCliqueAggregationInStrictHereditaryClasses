import CliqueDensityBudget

namespace CliqueAggregation

open scoped BigOperators

variable {V I : Type*} [DecidableEq V] [Fintype I]

noncomputable def commonRange {q : ℕ} (R : Finset V) (choices : Fin q → Finset V) : Finset V := by
  classical
  exact R.filter fun v => ∀ i, v ∈ choices i

theorem mem_commonRange {q : ℕ} {R : Finset V} {choices : Fin q → Finset V} {v : V} :
    v ∈ commonRange R choices ↔ v ∈ R ∧ ∀ i, v ∈ choices i := by
  classical
  exact Finset.mem_filter

theorem commonRange_subset {q : ℕ} {R : Finset V} {choices : Fin q → Finset V} :
    commonRange R choices ⊆ R := fun _ h => (mem_commonRange.mp h).1

theorem commonRange_mono {q : ℕ} {R : Finset V} {A B : Fin q → Finset V}
    (le : ∀ i, A i ⊆ B i) : commonRange R A ⊆ commonRange R B :=
  fun _ hv => mem_commonRange.mpr
    ⟨(mem_commonRange.mp hv).1, fun i => le i ((mem_commonRange.mp hv).2 i)⟩

private theorem commonRange_card_gap {q : ℕ} {R : Finset V} {A B : Fin q → Finset V}
    (le : ∀ i, A i ⊆ B i) {gap : ℕ}
    (localGap : ∀ i, (B i).card - (A i).card ≤ gap) :
    (commonRange R B).card - (commonRange R A).card ≤ q * gap := by
  classical
  have sub : commonRange R B \ commonRange R A ⊆ Finset.univ.biUnion (fun i => B i \ A i) := by
    intro v hv
    obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨vr, vb⟩ := mem_commonRange.mp inside
    have failure : ¬ ∀ i, v ∈ A i := fun all => outside (mem_commonRange.mpr ⟨vr, all⟩)
    obtain ⟨i, hi⟩ := not_forall.mp failure
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨vb i, hi⟩⟩
  calc
    _ = (commonRange R B \ commonRange R A).card :=
      (Finset.card_sdiff_of_subset (commonRange_mono le)).symm
    _ ≤ (Finset.univ.biUnion (fun i => B i \ A i)).card := Finset.card_le_card sub
    _ ≤ ∑ i, (B i \ A i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin q, gap :=
      Finset.sum_le_sum fun i _ => by rw [Finset.card_sdiff_of_subset (le i)]; exact localGap i
    _ = _ := by simp

omit [DecidableEq V] [Fintype I] in
private theorem nested_band {S : Finset I} (nonempty : S.Nonempty) (values : I → Finset V)
    (nested : ∀ i j, values i ⊆ values j ∨ values j ⊆ values i)
    {step band : ℕ} (stepPos : 0 < step) (membership : ∀ i ∈ S, (values i).card / step = band) :
    ∃ lo ∈ S, ∃ hi ∈ S, (∀ i ∈ S, values lo ⊆ values i ∧ values i ⊆ values hi) ∧
      (values hi).card - (values lo).card ≤ step - 1 := by
  obtain ⟨lo, hlo, least⟩ := S.exists_min_image (fun i => (values i).card) nonempty
  obtain ⟨hi, hhi, most⟩ := S.exists_max_image (fun i => (values i).card) nonempty
  refine ⟨lo, hlo, hi, hhi, ?_, ?_⟩
  · intro i hiS
    constructor
    · rcases nested lo i with direct | reverse
      · exact direct
      · exact (Finset.eq_of_subset_of_card_le reverse (least i hiS)).symm.subset
    · rcases nested i hi with direct | reverse
      · exact direct
      · exact (Finset.eq_of_subset_of_card_le reverse (most i hiS)).symm.subset
  · have lower := Nat.div_add_mod (values lo).card step
    have upper := Nat.div_add_mod (values hi).card step
    have rem := Nat.mod_lt (values hi).card stepPos
    rw [membership lo hlo] at lower
    rw [membership hi hhi] at upper
    omega

/-- Rounding each nested neighborhood by cardinality yields a constant-size
grid of lower and upper common ranges. -/
theorem nested_common_range_grid {q D : ℕ} (positive : 0 < D) (R : Finset V)
    (values : Fin q → I → Finset V)
    (sub : ∀ j i, values j i ⊆ R)
    (nested : ∀ j i i', values j i ⊆ values j i' ∨ values j i' ⊆ values j i) :
    ∃ F : Finset (Finset V × Finset V), F.card ≤ (D + 1) ^ q ∧
      (∀ X ∈ F, X.1 ⊆ X.2 ∧ X.2 ⊆ R ∧ X.2.card - X.1.card ≤ q * (R.card / D)) ∧
      (∀ f : Fin q → I, ∃ X ∈ F,
        X.1 ⊆ commonRange R (fun j => values j (f j)) ∧
        commonRange R (fun j => values j (f j)) ⊆ X.2) := by
  classical
  let step := R.card / D + 1
  have stepPos : 0 < step := by simp [step]
  have index (j i) : (values j i).card / step < D + 1 := by
    apply (Nat.div_lt_iff_lt_mul stepPos).2
    have bound := Finset.card_le_card (sub j i)
    have base := Nat.div_add_mod R.card D
    have rem := Nat.mod_lt R.card positive
    have within : R.card < step * D := by
      dsimp only [step]
      rw [Nat.add_mul, one_mul, Nat.mul_comm (R.card / D)]
      omega
    have larger : step * D ≤ step * (D + 1) := Nat.mul_le_mul_left step (by omega)
    rw [Nat.mul_comm (D + 1)]
    omega
  let code (j : Fin q) (i : I) : Fin (D + 1) := ⟨(values j i).card / step, index j i⟩
  let bucket (j : Fin q) (k : Fin (D + 1)) := (Finset.univ : Finset I).filter fun i => code j i = k
  let realizable := (Finset.univ : Finset (Fin q → Fin (D + 1))).filter
    fun c => ∀ j, (bucket j (c j)).Nonempty
  have endpoints (c : Fin q → Fin (D + 1)) (hc : c ∈ realizable) :
      ∃ X : Finset V × Finset V,
        (X.1 ⊆ X.2 ∧ X.2 ⊆ R ∧ X.2.card - X.1.card ≤ q * (R.card / D)) ∧
        ∀ f : Fin q → I, (∀ j, code j (f j) = c j) →
          X.1 ⊆ commonRange R (fun j => values j (f j)) ∧
          commonRange R (fun j => values j (f j)) ⊆ X.2 := by
    have all := (Finset.mem_filter.mp hc).2
    have bands (j : Fin q) := nested_band (all j) (values j) (nested j) stepPos
      (band := (c j).val) fun i hi =>
        congrArg Fin.val (Finset.mem_filter.mp hi).2
    choose lo hlo hi hhi contains gaps using bands
    let A (j : Fin q) := values j (lo j)
    let B (j : Fin q) := values j (hi j)
    have subRange (j) : A j ⊆ B j := (contains j (hi j) (hhi j)).1
    have gap (j) : (B j).card - (A j).card ≤ R.card / D := by
      simpa [A, B, step] using gaps j
    refine ⟨(commonRange R A, commonRange R B),
      ⟨commonRange_mono subRange, commonRange_subset, commonRange_card_gap subRange gap⟩, ?_⟩
    intro f same
    have belongs (j) : f j ∈ bucket j (c j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, same j⟩
    exact ⟨commonRange_mono (fun j => (contains j (f j) (belongs j)).1),
      commonRange_mono (fun j => (contains j (f j) (belongs j)).2)⟩
  choose assigned properties using (fun c : ↥realizable => endpoints c.val c.property)
  let F := (Finset.univ : Finset ↥realizable).image assigned
  refine ⟨F, ?_, ?_, ?_⟩
  · have le := realizable.card_le_univ
    exact Finset.card_image_le.trans (by simpa using le)
  · intro X hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact (properties c).1
  · intro f
    let c (j : Fin q) := code j (f j)
    have inRealizable : c ∈ realizable := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun j => ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    let value : ↥realizable := ⟨c, inRealizable⟩
    exact ⟨assigned value, Finset.mem_image.mpr ⟨value, Finset.mem_univ _, rfl⟩,
      (properties value).2 f (fun _ => rfl)⟩

end CliqueAggregation

#print axioms CliqueAggregation.nested_common_range_grid
