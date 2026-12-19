import Mathlib

namespace CliqueAggregation

variable {V : Type*} {G : SimpleGraph V}

private theorem clique_pairs_le_edges {K X : Finset V} (clique : G.IsClique (K : Set V))
    (sub : K ⊆ X) :
    K.card.choose 2 ≤ (G.induce (X : Set V)).edgeSet.ncard := by
  classical
  let inclusion : {v // v ∈ (K : Set V)} ↪ {v // v ∈ (X : Set V)} :=
    ⟨fun v => ⟨v.val, sub v.property⟩, fun _ _ h => Subtype.ext (congrArg (fun v : {x // x ∈ (X : Set V)} => v.val) h)⟩
  have le :
      (G.induce (K : Set V)).map inclusion ≤ G.induce (X : Set V) :=
    SimpleGraph.map_le_of_le_comap fun _ _ h => h
  have cards := Finset.card_le_card (SimpleGraph.edgeFinset_mono le)
  rw [SimpleGraph.card_edgeFinset_map] at cards
  simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at cards
  rw [G.induce_eq_top.mpr clique] at cards
  have topCount : (⊤ : SimpleGraph {v // v ∈ (K : Set V)}).edgeSet.ncard = K.card.choose 2 := by
    simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_coe,
      Set.ncard_coe_finset] using
      (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := {v // v ∈ (K : Set V)}))
  exact topCount ▸ cards

private theorem choose_density {B x m : ℕ} (positive : 0 < B) (sub : m ≤ x)
    (budget : (x - m) * B ≤ m) :
    (1 - 4 / (B : ℝ)) * (x.choose 2 : ℝ) ≤ (m.choose 2 : ℝ) := by
  have bPos : (0 : ℝ) < B := by exact_mod_cast positive
  by_cases small : x ≤ 1
  · have h : x.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h]
  · have xLarge : (2 : ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
    have xPos : (0 : ℝ) ≤ x := by positivity
    have mLe : (m : ℝ) ≤ x := by exact_mod_cast sub
    have spare : ((x : ℝ) - m) * B ≤ (m : ℝ) := by
      exact_mod_cast budget
    have spareLe : (x : ℝ) - m ≤ x / (B : ℝ) :=
      (le_div_iff₀ bPos).mpr (spare.trans mLe)
    rw [Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
    have gap :
        ((x : ℝ) - m) * ((x : ℝ) + m - 1) ≤ (x / (B : ℝ)) * (2 * x) :=
      mul_le_mul spareLe (by linarith) (by linarith) (div_nonneg xPos bPos.le)
    have size : (x / (B : ℝ)) * (2 * x) ≤
        (4 / (B : ℝ)) * (x * ((x : ℝ) - 1)) := by
      have one : (x : ℝ) * (2 * x) ≤ 4 * (x * ((x : ℝ) - 1)) := by
        nlinarith [mul_nonneg xPos (sub_nonneg.mpr xLarge)]
      convert div_le_div_of_nonneg_right one bPos.le using 1 <;> ring
    nlinarith only [gap.trans size]

theorem dense_of_clique_budget {K X : Finset V} {B : ℕ} (positive : 0 < B)
    (clique : G.IsClique (K : Set V)) (sub : K ⊆ X)
    (budget : (X.card - K.card) * B ≤ K.card) :
    (1 - 4 / (B : ℝ)) * (X.card.choose 2 : ℝ) ≤
      ((G.induce (X : Set V)).edgeSet.ncard : ℝ) := by
  have edges : (K.card.choose 2 : ℝ) ≤ ((G.induce (X : Set V)).edgeSet.ncard : ℝ) := by
    exact_mod_cast clique_pairs_le_edges clique sub
  exact (choose_density positive (Finset.card_le_card sub) budget).trans edges

end CliqueAggregation

#print axioms CliqueAggregation.dense_of_clique_budget
