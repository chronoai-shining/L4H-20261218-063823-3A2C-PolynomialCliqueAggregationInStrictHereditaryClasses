import Mathlib

namespace CliqueAggregation

abbrev HalfgraphVertices (q m : ℕ) := (Fin q × Fin m) ⊕ (Fin q × Fin m)

private def halfgraphAdj {q m : ℕ} : HalfgraphVertices q m → HalfgraphVertices q m → Prop
  | .inl a, .inl b | .inr a, .inr b => a ≠ b
  | .inl a, .inr b | .inr b, .inl a => a.1 ≠ b.1 ∨ a.2 < b.2

def joinedHalfgraphs (q m : ℕ) : SimpleGraph (HalfgraphVertices q m) where
  Adj := halfgraphAdj
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    all_goals first | exact h | exact Ne.symm h
  loopless := by
    constructor
    intro a
    cases a <;> exact fun h => h rfl

theorem joinedHalfgraphs_order (q m : ℕ) :
    Fintype.card (HalfgraphVertices q m) = 2 * q * m := by
  simp [HalfgraphVertices, two_mul, Nat.add_mul]

/-- Vertices from one left block have nested right neighborhoods. -/
theorem joinedHalfgraphs_left_nested {q m : ℕ} (i : Fin q) (a b : Fin m) :
    (∀ v : Fin q × Fin m,
      (joinedHalfgraphs q m).Adj (.inl (i, a)) (.inr v) →
        (joinedHalfgraphs q m).Adj (.inl (i, b)) (.inr v)) ∨
    (∀ v : Fin q × Fin m,
      (joinedHalfgraphs q m).Adj (.inl (i, b)) (.inr v) →
        (joinedHalfgraphs q m).Adj (.inl (i, a)) (.inr v)) := by
  rcases le_total a b with le | le
  · right
    intro v h
    change i ≠ v.1 ∨ b < v.2 at h
    rcases h with different | h
    · exact Or.inl different
    · exact Or.inr (le.trans_lt h)
  · left
    intro v h
    change i ≠ v.1 ∨ a < v.2 at h
    rcases h with different | h
    · exact Or.inl different
    · exact Or.inr (le.trans_lt h)

def halfgraphThreshold {q m : ℕ} (threshold : Fin q → Fin (m + 1)) :
    Set (HalfgraphVertices q m) :=
  {v | match v with
       | .inl (i, a) => a.val < (threshold i).val
       | .inr (i, b) => (threshold i).val ≤ b.val}

theorem halfgraphThreshold_isClique {q m : ℕ} (threshold : Fin q → Fin (m + 1)) :
    (joinedHalfgraphs q m).IsClique (halfgraphThreshold threshold) := by
  rintro (⟨i, a⟩ | ⟨i, a⟩) ha (⟨j, b⟩ | ⟨j, b⟩) hb ne
  · exact (ne ∘ congrArg Sum.inl)
  · by_cases same : i = j
    · subst j
      change a.val < (threshold i).val at ha
      change (threshold i).val ≤ b.val at hb
      exact Or.inr (Nat.lt_of_lt_of_le ha hb)
    · exact Or.inl same
  · by_cases same : j = i
    · subst j
      change b.val < (threshold i).val at hb
      change (threshold i).val ≤ a.val at ha
      exact Or.inr (Nat.lt_of_lt_of_le hb ha)
    · exact Or.inl same
  · exact (ne ∘ congrArg Sum.inr)

theorem halfgraphThreshold_maximal {q m : ℕ} (threshold : Fin q → Fin (m + 1))
    {X : Set (HalfgraphVertices q m)} (clique : (joinedHalfgraphs q m).IsClique X)
    (contains : halfgraphThreshold threshold ⊆ X) : X = halfgraphThreshold threshold := by
  apply Set.Subset.antisymm ?_ contains
  rintro (⟨i, a⟩ | ⟨i, b⟩) member
  · by_contra! outside
    change ¬ a.val < (threshold i).val at outside
    have lower := Nat.le_of_not_gt outside
    let b : Fin m := ⟨(threshold i).val, lower.trans_lt a.isLt⟩
    have right : Sum.inr (i, b) ∈ halfgraphThreshold threshold := by
      change (threshold i).val ≤ b.val
      exact le_rfl
    have edge := clique member (contains right) Sum.inl_ne_inr
    change i ≠ i ∨ a.val < b.val at edge
    exact (edge.resolve_left (fun h => h rfl)).not_ge lower
  · by_contra! outside
    change ¬ (threshold i).val ≤ b.val at outside
    have left : Sum.inl (i, b) ∈ halfgraphThreshold threshold := Nat.lt_of_not_ge outside
    have edge := clique (contains left) member Sum.inl_ne_inr
    change i ≠ i ∨ b.val < b.val at edge
    exact (edge.resolve_left (fun h => h rfl)).false

private theorem halfgraphThreshold_injective (q m : ℕ) :
    Function.Injective (halfgraphThreshold (q := q) (m := m)) := by
  intro first second same
  funext i
  apply le_antisymm
  · by_contra! lt
    let a : Fin m := ⟨(second i).val, by have := (first i).isLt; omega⟩
    have belongs : Sum.inl (i, a) ∈ halfgraphThreshold first := lt
    rw [same] at belongs
    change a.val < _ at belongs
    exact (lt_irrefl _ belongs)
  · by_contra! lt
    let a : Fin m := ⟨(first i).val, by have := (second i).isLt; omega⟩
    have belongs : Sum.inl (i, a) ∈ halfgraphThreshold second := lt
    rw [← same] at belongs
    change a.val < _ at belongs
    exact (lt_irrefl _ belongs)

/-- The exact clique-cover exponent q is necessary on this family. -/
theorem joinedHalfgraphs_exact_cover_lower_bound (q m : ℕ)
    (F : Finset (Finset (HalfgraphVertices q m)))
    (clique : ∀ X ∈ F, (joinedHalfgraphs q m).IsClique (X : Set (HalfgraphVertices q m)))
    (covers : ∀ K : Finset (HalfgraphVertices q m),
      (joinedHalfgraphs q m).IsClique (K : Set (HalfgraphVertices q m)) →
        ∃ X ∈ F, K ⊆ X) :
    (m + 1) ^ q ≤ F.card := by
  classical
  have member (threshold : Fin q → Fin (m + 1)) : (halfgraphThreshold threshold).toFinset ∈ F := by
    have eq : ((halfgraphThreshold threshold).toFinset : Set (HalfgraphVertices q m)) =
        halfgraphThreshold threshold := Set.coe_toFinset _
    have hc : (joinedHalfgraphs q m).IsClique
        ((halfgraphThreshold threshold).toFinset : Set (HalfgraphVertices q m)) := by
      rw [eq]
      exact halfgraphThreshold_isClique threshold
    obtain ⟨X, hX, contains⟩ := covers (halfgraphThreshold threshold).toFinset hc
    have sub : halfgraphThreshold threshold ⊆ (X : Set (HalfgraphVertices q m)) := by
      rw [← eq]
      exact contains
    have exactClique := halfgraphThreshold_maximal threshold (clique X hX) sub
    rw [← eq, Finset.coe_inj] at exactClique
    exact exactClique ▸ hX
  let witness (t : Fin q → Fin (m + 1)) : ↥F := ⟨(halfgraphThreshold t).toFinset, member t⟩
  have injective : Function.Injective witness := by
    intro a b equal
    have same := congrArg Subtype.val equal
    exact halfgraphThreshold_injective q m (Set.toFinset_inj.mp same)
  simpa using Fintype.card_le_of_injective witness injective

/-- No uniform polynomial bound of degree smaller than q works for exact
clique containers on all members of the family. -/
theorem joinedHalfgraphs_exact_cover_exponent (q A d : ℕ)
    (bound : ∀ m : ℕ, ∃ F : Finset (Finset (HalfgraphVertices q m)),
      F.card ≤ A * (Fintype.card (HalfgraphVertices q m) + 1) ^ d ∧
      (∀ X ∈ F, (joinedHalfgraphs q m).IsClique (X : Set (HalfgraphVertices q m))) ∧
      (∀ K : Finset (HalfgraphVertices q m),
        (joinedHalfgraphs q m).IsClique (K : Set (HalfgraphVertices q m)) →
          ∃ X ∈ F, K ⊆ X)) :
    q ≤ d := by
  by_contra! hd
  let m := A * (2 * q + 1) ^ d
  obtain ⟨F, card, cliques, covers⟩ := bound m
  rw [joinedHalfgraphs_order] at card
  have lower := joinedHalfgraphs_exact_cover_lower_bound q m F cliques covers
  have first : (m + 1) ^ (d + 1) ≤ (m + 1) ^ q := Nat.pow_le_pow_right (by omega) hd
  have order : 2 * q * m + 1 ≤ (2 * q + 1) * (m + 1) := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  have boundProduct : A * (2 * q * m + 1) ^ d ≤ m * (m + 1) ^ d := by
    calc
      _ ≤ A * ((2 * q + 1) * (m + 1)) ^ d :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_left order d)
      _ = _ := by rw [mul_pow, ← Nat.mul_assoc]
  have contradiction := first.trans (lower.trans (card.trans boundProduct))
  rw [pow_succ, Nat.mul_comm ((m+1)^d) (m+1), Nat.add_mul, one_mul] at contradiction
  have positive : 0 < (m + 1) ^ d := pow_pos (by omega) _
  omega

end CliqueAggregation

#print axioms CliqueAggregation.joinedHalfgraphs_exact_cover_lower_bound
#print axioms CliqueAggregation.joinedHalfgraphs_exact_cover_exponent
