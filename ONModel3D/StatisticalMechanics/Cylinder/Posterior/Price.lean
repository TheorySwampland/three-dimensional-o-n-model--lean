module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Mismatch

/-! A continuous two-sided exponential majorant for the probability of a nonpositive overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram
open Stiffness.Frozen (Wiring signAt average)
open FixedCenter.Large.Wick (signed energy)
open Stiffness.Mark (signMean signSum mass along vectors)
open Real (exp)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β δ h m t : ℝ} {a g : T → ℝ} {p : Site →+ T} {x y : T} {U : Finset Site}

def score (S : Finset T) (m t : ℝ) (w : T → ℝ) :=
  exp (t * ((∑ z ∈ S, w z) - S.card * m))

def post (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (S : Finset T) (m t : ℝ) :=
  signMean (High.J β p) g (fun b => score S m t (signed b a)) a

def price (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (S : Finset T) (m t : ℝ) :=
  exp (-(t * (S.card * (m/2)^2))) *
    (post β p a g S m (4*t) + post β p a g S m (-(4*t)))

theorem post_eq (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (S : Finset T) (m t : ℝ) :
    post β p a g S m t = laplace ((wire p).chance (strength β p a g))
      (fun z b => signAt b (some z) * a z) S m t := by
  rw [post, mean]
  simp only [score, Wiring.mean, Function.comp_apply, signed, encode_sign]
  rfl

theorem price_pos (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (S : Finset T) (m t : ℝ) :
    0 ≤ price β p a g S m t := by
  rw [price, post_eq, post_eq]
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg
    (laplace_pos fun b => (Wiring.chance_pos _ _ b).le)
    (laplace_pos fun b => (Wiring.chance_pos _ _ b).le))

theorem overlap_bound (hβ : 0 ≤ β) (hg : ∀ i, 0 ≤ g i) (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    (p : Site →+ T) (x : T) (hm : m ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (hu : U.Nonempty) :
    overlap β p a g x U ≤ price β p a g (U.image (place x p)) m t := by
  let X (z : T) (b : T → Bool) := signAt b (some z) * a z
  have hX (i : T) : Monotone (X i) :=
    fun _ _ h => mul_le_mul_of_nonneg_right (sign_increasing _ h) (ha _).1
  have hb (i b) : |X i b| ≤ 1 := by
    unfold X
    rw [abs_mul, Stiffness.Frozen.abs_signAt, one_mul, abs_of_nonneg (ha _).1]
    exact (ha _).2
  have he (z : T) (b c : T → Bool) : X z b * X z c =
      a z ^ 2 * (signAt b (some z) * signAt c (some z)) := by unfold X; ring
  have h := mismatch_bound (associated (wire p) (strength_nonneg hβ p (fun i => (ha i).1) hg))
    ht hm hX hb (hu.image (place x p))
  rw [price, post_eq, post_eq]
  simp only [he] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
