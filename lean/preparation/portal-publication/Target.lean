import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (ε : ℝ), 0 < ε →
    ∃ (A d : ℕ), 0 < A ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (¬ ∃ f : Fin m → Fin n, Function.Injective f ∧
          ∀ u v : Fin m, H.Adj u v ↔ G.Adj (f u) (f v)) →
        ∃ F : Finset (Finset (Fin n)),
          F.card ≤ A * (n + 1) ^ d ∧
          (∀ X ∈ F, (1 - ε) * (Nat.choose X.card 2 : ℝ) ≤
            ((G.induce (X : Set (Fin n))).edgeSet.ncard : ℝ)) ∧
          (∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) →
            ∃ X ∈ F, K ⊆ X)
