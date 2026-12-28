module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Price

/-! The exponential sign test is a ratio of two strictly positive partition functions. -/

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

omit [AddCommGroup T] [Fintype T] [DecidableEq T] in
theorem continuous_score (S : Finset T) (m t : ℝ) : Continuous (score S m t) := by
  unfold score
  fun_prop

def shifted (g : T → ℝ) (S : Finset T) (t : ℝ) : T → ℝ :=
  fun i => g i + if i ∈ S then t else 0

omit [AddCommGroup T] in
theorem shifted_sum (g : T → ℝ) (S : Finset T) (t : ℝ) (u : T → ℝ) :
    ∑ i, shifted g S t i * u i = (∑ i, g i * u i) + t * ∑ i ∈ S, u i := by
  simp [shifted, add_mul, Finset.sum_add_distrib, ite_mul, Finset.mul_sum]

theorem post_mass (β : ℝ) (p : Site →+ T) (a g : T → ℝ) (S : Finset T) (m t : ℝ) :
    post β p a g S m t =
      (exp (-(t * (S.card * m))) * mass (High.J β p) (shifted g S t) a) / mass (High.J β p) g a := by
  rw [post, signMean]
  refine congrArg (· / _) ?_
  rw [mass, signSum, signSum, ← mul_div_assoc, Finset.mul_sum]
  refine congrArg (· / _) ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [score, shifted_sum, one_mul, ← Real.exp_add, ← Real.exp_add]
  exact congrArg exp (by ring)

theorem continuous_post (β : ℝ) (p : Site →+ T) (g : T → ℝ) (S : Finset T) (m t : ℝ) :
    Continuous fun a => post β p a g S m t := by
  simp only [post_mass]
  exact (continuous_const.mul (Stiffness.Mark.contDiff_mass (n := 0)).continuous).div
    (Stiffness.Mark.contDiff_mass (n := 0)).continuous
    (fun _ => (Stiffness.Mark.mass_pos _).ne')

theorem continuous_price (β : ℝ) (p : Site →+ T) (g : T → ℝ) (S : Finset T) (m t : ℝ) :
    Continuous fun a => price β p a g S m t :=
  continuous_const.mul ((continuous_post _ _ _ _ _ _).add (continuous_post _ _ _ _ _ _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
