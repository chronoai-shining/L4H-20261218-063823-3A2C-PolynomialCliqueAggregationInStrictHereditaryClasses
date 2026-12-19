import Mathlib

namespace CliqueAggregation

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- This is the density predicate from the admitted clique-aggregation target. -/
def Dense (G : SimpleGraph V) (epsilon : ℝ) (X : Finset V) : Prop :=
  (1 - epsilon) * (X.card.choose 2 : ℝ) ≤ ((G.induce (X : Set V)).edgeSet.ncard : ℝ)

def Aggregator (G : SimpleGraph V) (epsilon : ℝ) (F : Finset (Finset V)) : Prop :=
  (∀ X ∈ F, Dense G epsilon X) ∧
  ∀ K : Finset V, G.IsClique (K : Set V) → ∃ X ∈ F, K ⊆ X

omit [Fintype V] in
private theorem clique_dense {G : SimpleGraph V} {epsilon : ℝ} (positive : 0 ≤ epsilon)
    {K : Finset V} (clique : G.IsClique (K : Set V)) : Dense G epsilon K := by
  classical
  have card : ((G.induce (K : Set V)).edgeSet.ncard : ℝ) = (K.card.choose 2 : ℝ) := by
    rw [G.induce_eq_top.mpr clique]
    exact_mod_cast (show (⊤ : SimpleGraph {v // v ∈ (K : Set V)}).edgeSet.ncard = K.card.choose 2 by
      simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_coe, Set.ncard_coe_finset] using
        (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := {v // v ∈ (K : Set V)})))
  unfold Dense
  rw [card]
  nlinarith [show 0 ≤ (K.card.choose 2 : ℝ) by positivity]

private theorem enough_pairs {s D : Nat} {epsilon : ℝ} (positive : 0 < epsilon)
    (large : ⌈4 * (D : ℝ) / epsilon⌉₊ + 1 ≤ s) :
    (D : ℝ) * s ≤ (epsilon / 2) * (s.choose 2 : ℝ) := by
  have before : 4 * (D : ℝ) / epsilon ≤ (s : ℝ) - 1 := by
    have hcast : (⌈4 * (D : ℝ) / epsilon⌉₊ : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast large
    have ceil := Nat.le_ceil (4 * (D : ℝ) / epsilon)
    linarith
  have before' := (div_le_iff₀ positive).mp before
  have scaled := mul_le_mul_of_nonneg_right before' (show 0 ≤ (s : ℝ) by positivity)
  have sPos : 1 ≤ s := by omega
  have choose : 2 * (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
    have eq : 2 * s.choose 2 = s * (s - 1) := by
      rw [Nat.choose_two_right, mul_comm 2, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self s)]
    have lifted : (2 : ℝ) * (s.choose 2 : ℝ) = (s : ℝ) * (↑(s - 1) : ℝ) := by exact_mod_cast eq
    rwa [Nat.cast_sub sPos, Nat.cast_one] at lifted
  nlinarith [congrArg (epsilon * ·) choose]

/-- Deleting at most D times the number of vertices in each induced subgraph
preserves clique aggregation. Retain the large old containers and add each
remaining small clique individually. -/
theorem aggregator_after_sparse_edge_deletion {G H : SimpleGraph V} (sub : G ≤ H)
    {D : Nat} {epsilon : ℝ} (positive : 0 < epsilon)
    (deleted : ∀ X : Finset V, (H.induce (X : Set V)).edgeSet.ncard ≤
      (G.induce (X : Set V)).edgeSet.ncard + D * X.card)
    {F : Finset (Finset V)} (old : Aggregator H (epsilon / 2) F) :
    ∃ F' : Finset (Finset V), Aggregator G epsilon F' ∧
      F'.card ≤ F.card + ∑ i ∈ range (⌈4 * (D : ℝ) / epsilon⌉₊ + 1), (Fintype.card V).choose i := by
  classical
  let cutoff := ⌈4 * (D : ℝ) / epsilon⌉₊ + 1
  let large := F.filter (fun X => cutoff ≤ X.card)
  let smallSets := (range cutoff).biUnion (fun i => (univ : Finset V).powersetCard i)
  let smallCliques := smallSets.filter (fun (K : Finset V) => G.IsClique (↑K : Set V))
  refine ⟨large ∪ smallCliques, ⟨?_, ?_⟩, ?_⟩
  · intro X found
    rcases mem_union.mp found with largeMem | smallMem
    · obtain ⟨inOld, enough⟩ := mem_filter.mp largeMem
      have wasDense := old.1 X inOld
      have gap := enough_pairs positive enough
      have loss : ((H.induce (X : Set V)).edgeSet.ncard : ℝ) ≤
          ((G.induce (X : Set V)).edgeSet.ncard : ℝ) + (D : ℝ) * X.card := by
        exact_mod_cast deleted X
      unfold Dense at wasDense ⊢
      nlinarith only [gap, loss, wasDense]
    · exact clique_dense positive.le (mem_filter.mp smallMem).2
  · intro K clique
    have inOld : H.IsClique (K : Set V) := fun u hu v hv ne => sub (clique hu hv ne)
    obtain ⟨X, inFamily, contains⟩ := old.2 K inOld
    by_cases enough : cutoff ≤ X.card
    · exact ⟨X, mem_union_left _ (mem_filter.mpr ⟨inFamily, enough⟩), contains⟩
    · have smallK : K.card < cutoff := (card_le_card contains).trans_lt (lt_of_not_ge enough)
      have subset : K ⊆ (univ : Finset V) := subset_univ K
      have listed : K ∈ smallSets := mem_biUnion.mpr
        ⟨K.card, mem_range.mpr smallK, mem_powersetCard.mpr ⟨subset, rfl⟩⟩
      exact ⟨K, mem_union_right _ (mem_filter.mpr ⟨listed, clique⟩), Subset.rfl⟩
  · have smallBound : smallSets.card ≤ ∑ i ∈ range cutoff, (Fintype.card V).choose i := by
      simpa [smallSets, card_powersetCard] using
        (card_biUnion_le (s := range cutoff) (t := fun i => (univ : Finset V).powersetCard i))
    exact (card_union_le _ _).trans (Nat.add_le_add (card_filter_le _ _)
      ((card_filter_le _ _).trans smallBound))


/-- A bound polynomial in the graph order is preserved for fixed epsilon and D. -/
theorem polynomial_aggregator_after_sparse_edge_deletion {G H : SimpleGraph V} (sub : G ≤ H)
    {D A d : Nat} {epsilon : ℝ} (positive : 0 < epsilon)
    (deleted : ∀ X : Finset V, (H.induce (X : Set V)).edgeSet.ncard ≤
      (G.induce (X : Set V)).edgeSet.ncard + D * X.card)
    {F : Finset (Finset V)} (old : Aggregator H (epsilon / 2) F)
    (size : F.card ≤ A * (Fintype.card V + 1)^d) :
    let cutoff := ⌈4 * (D : ℝ) / epsilon⌉₊ + 1
    ∃ F' : Finset (Finset V), Aggregator G epsilon F' ∧
      F'.card ≤ (A + cutoff) * (Fintype.card V + 1)^(max d cutoff) := by
  intro cutoff
  obtain ⟨F', aggregation, bound⟩ := aggregator_after_sparse_edge_deletion sub positive deleted old
  refine ⟨F', aggregation, bound.trans ?_⟩
  let n := Fintype.card V
  let exponent := max d cutoff
  have oldBound : F.card ≤ A * (n+1)^exponent :=
    size.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have added : (∑ i ∈ range cutoff, n.choose i) ≤ cutoff * (n+1)^exponent := by
    calc
      _ ≤ ∑ _ ∈ range cutoff, (n+1)^exponent := sum_le_sum fun i hi => by
        have le : i ≤ exponent := (Nat.le_of_lt (mem_range.mp hi)).trans (le_max_right _ _)
        exact (Nat.choose_le_pow n i).trans ((Nat.pow_le_pow_left (by omega : n ≤ n+1) i).trans
          (Nat.pow_le_pow_right (by omega) le))
      _ = _ := by simp
  exact (Nat.add_le_add oldBound added).trans_eq (Nat.add_mul _ _ _).symm


/-- The local loss hypothesis follows from maximum degree at most 2D in the
 graph of deleted edges. -/
theorem induced_edge_loss_of_deleted_degree {G H : SimpleGraph V} (sub : G ≤ H)
    {D : Nat} (degree : ∀ v, ((H \ G).neighborSet v).ncard ≤ 2 * D) (X : Finset V) :
    (H.induce (X : Set V)).edgeSet.ncard ≤ (G.induce (X : Set V)).edgeSet.ncard + D * X.card := by
  classical
  let Y := {v // v ∈ (X : Set V)}
  let A : SimpleGraph Y := H.induce (X : Set V)
  let B : SimpleGraph Y := G.induce (X : Set V)
  let R : SimpleGraph Y := (H \ G).induce (X : Set V)
  have inside : B ≤ A := fun _ _ h => sub h
  have bounded (v : Y) : R.degree v ≤ 2 * D := by
    let e : R.neighborSet v ↪ (H \ G).neighborSet v.val :=
      ⟨fun u => ⟨u.val.val, u.property⟩, fun u z same => by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : (H \ G).neighborSet v.val => z.val) same⟩
    have ca := Fintype.card_le_of_embedding e
    rw [SimpleGraph.card_neighborSet_eq_degree] at ca
    simpa only [Set.fintypeCard_eq_ncard] using ca.trans (by
      simpa only [Set.fintypeCard_eq_ncard] using degree v.val)
  have sum : 2 * R.edgeFinset.card ≤ (2 * D) * X.card := by
    rw [← R.sum_degrees_eq_twice_card_edges]
    apply (Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset Y)) => bounded v).trans_eq
    simp [Y, Nat.mul_comm]
  have cardR : R.edgeFinset.card ≤ D * X.card := by
    rw [Nat.mul_assoc] at sum
    omega
  have subset : B.edgeFinset ⊆ A.edgeFinset := SimpleGraph.edgeFinset_mono inside
  have cardDiff : R.edgeFinset.card = A.edgeFinset.card - B.edgeFinset.card := by
    have same := congrArg (fun J : SimpleGraph Y => J.edgeSet.ncard) (show R = A \ B from rfl)
    have sameFinset : R.edgeFinset.card = (A \ B).edgeFinset.card := by
      simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using same
    rw [sameFinset, SimpleGraph.edgeFinset_sdiff, Finset.card_sdiff_of_subset subset]
  have smaller := Finset.card_le_card subset
  have count : A.edgeFinset.card ≤ B.edgeFinset.card + D*X.card := by omega
  simpa only [A, B, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using count

end CliqueAggregation

#print axioms CliqueAggregation.aggregator_after_sparse_edge_deletion

#print axioms CliqueAggregation.polynomial_aggregator_after_sparse_edge_deletion

#print axioms CliqueAggregation.induced_edge_loss_of_deleted_degree
