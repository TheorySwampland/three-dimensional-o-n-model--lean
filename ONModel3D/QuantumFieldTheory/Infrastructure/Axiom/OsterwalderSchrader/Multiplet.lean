module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Distribution
public import ONModel3D.QuantumFieldTheory.Infrastructure.Axiom.OsterwalderSchrader.ScalarField

/-!
# Schwinger distributions for a multiplet of real scalar fields

Each spacetime insertion has an internal label. The labels move with their
arguments under permutations. The reflected quadratic form includes cross
terms between different labels and orders, including the empty word.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Axiom.OsterwalderSchrader

open QFTInfra.Field.CorrelationFunction

open QFTInfra.Foundation

variable {d : ℕ} {Label : Type*}

/-- Reflection positivity for any finite collection of labelled tests.
The first list keeps its order, as in `OSTensorRelation`. The tests can
encode arbitrary complex coefficients and repeated component words. -/
def JointReflectionPositive (S : JointDistribution d Label) : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ) (l : (i : Fin k) → Fin (n i) → Label)
    (f : (i : Fin k) → Test d (n i)),
    (∀ i, tsupport ⇑(f i) ⊆ orderedPositiveTimeRegion d (n i)) →
    ∀ h : (i j : Fin k) → Test d (n i + n j),
      (∀ i j, OSTensorRelation (f i) (f j) (h i j)) →
      let q := ∑ i, ∑ j, S (n i + n j) (Fin.append (l i) (l j)) (h i j)
      q.im = 0 ∧ 0 ≤ q.re

/-- E0–E4 with the OS II growth bound. Continuity and complex linearity
are built into `JointDistribution`. Euclidean invariance, permutation symmetry
and clustering hold on full tests. The growth bound uses the restriction
to tests flat at coincidences. Its constants work for every label list. -/
structure IsOSMultiplet (S : JointDistribution d Label) : Prop where
  normalized : ∀ (l : Fin 0 → Label) (f : Test d 0), S 0 l f = f 0
  reality : ∀ (n : ℕ) (l : Fin n → Label) (f g : Test d n),
    (∀ x, g x = starRingEnd ℂ (f (timeReflectionN d x))) →
    S n l g = starRingEnd ℂ (S n l f)
  growth : ∃ (s : ℕ) (A γ : ℝ), 0 < s ∧ 0 < A ∧
    ∀ (n : ℕ), 0 < n → ∀ (l : Fin n → Label) (f : ZeroTest d n),
      ‖S n l f.val‖ ≤ A * (n.factorial : ℝ) ^ γ * growthSeminorm (n * s) f.val
  euclidean : ∀ (n : ℕ) (l : Fin n → Label) (Q : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (a : Point d), Q.transpose * Q = 1 → ∀ f g : Test d n,
      (∀ x, g x = f (fun i => Q.mulVec (x i) + a)) → S n l g = S n l f
  positive : JointReflectionPositive S
  symmetric : ∀ (n : ℕ) (l : Fin n → Label) (σ : Equiv.Perm (Fin n)) (f g : Test d n),
    (∀ x, g x = f (x ∘ σ)) → S n l g = S n (l ∘ σ) f
  cluster : ∀ (n m : ℕ) (l : Fin n → Label) (b : Fin m → Label)
    (f : Test d n) (g : Test d m) (ε : ℝ), 0 < ε →
    ∃ R : ℝ, 0 < R ∧ ∀ a : Point d, a 0 = 0 →
      R ^ 2 < ∑ i : Fin d, (a i.succ) ^ 2 →
      ∀ h : Test d (n + m),
        (∀ x, h x = f (fun i => x (Fin.castAdd m i)) *
          g (fun j => x (Fin.natAdd n j) - a)) →
        ‖S (n + m) (Fin.append l b) h - S n l f * S m b g‖ < ε

end QFTInfra.Axiom.OsterwalderSchrader
end
