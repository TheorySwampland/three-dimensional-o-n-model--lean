module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of the smeared two-point norm by the real flow
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open MeasureTheory QFTInfra.WightmanAxiom

variable {x y : Point 2} (s : ℝ)

theorem interval_move (hx : x ∈ region) (hy : y ∈ region) :
    minkowski (flowPoint s x - flowPoint s y) (flowPoint s x - flowPoint s y) =
      (flowFactor s x * flowFactor s y) * minkowski (x-y) (x-y) := by
  have he := Real.exp_neg s
  rw [interval_eq, rise_move s _ hy, fall_move s _ hy, profile_move s _ hy,
    rise_swap y (flowPoint s x), ← rise_swap (flowPoint s x) y,
    profile_swap y (flowPoint s x), rise_move s _ hx, fall_move s _ hx, profile_move s _ hx,
    rise_swap x y, ← rise_swap y x, profile_swap x y, interval_eq]
  rw [he]
  field_simp

theorem real_covariant (Δ c : ℝ) (hx : x ∈ region) (hy : y ∈ region) :
    flowFactor s x ^ Δ * (flowFactor s y ^ Δ * realKernel Δ c (flowPoint s x) (flowPoint s y)) =
      realKernel Δ c x y := by
  have h₁ := factor_pos s hx
  have h₂ := factor_pos s hy
  have hp := mul_pos h₁ h₂
  have h₃ := Real.rpow_pos_of_pos h₁ Δ
  have h₄ := Real.rpow_pos_of_pos h₂ Δ
  simp only [realKernel, interval_move s hx hy, mul_pos_iff_of_pos_left hp]
  rw [abs_mul, abs_of_pos hp, Real.mul_rpow hp.le (abs_nonneg _),
    Real.rpow_neg hp.le, Real.mul_rpow h₁.le h₂.le]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {Δ c : ℝ} {f : RealTest}

private theorem iterated {g : RealTest} (hi : Integrable (density Δ c g)) :
    (∫ p, density Δ c g p) = ∫ x, g x * ∫ y, g y * realKernel Δ c x y := by
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp only [density, integral_const_mul]

theorem invariant (ht : TwoPoint J Δ c) (hf : Inside region f) :
    (∫ p, density Δ c (action Δ hf s) p) = ∫ p, density Δ c f p := by
  let g := action Δ hf s
  rw [iterated (ht.quadratic g (action_inside Δ hf s).1).1, iterated (ht.quadratic f hf.1).1]
  have ho := action_integral Δ hf s (fun x => ∫ y, g y * realKernel Δ c x y)
  simp only [smul_eq_mul] at ho
  rw [ho]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hi := action_integral Δ hf s (fun y => realKernel Δ c (flowPoint (-s) x) y)
  simp only [smul_eq_mul] at hi
  dsimp only [g]
  rw [hi, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hx : x ∈ tsupport ⇑f
  · by_cases hy : y ∈ tsupport ⇑f
    · dsimp only
      rw [← real_covariant (-s) Δ c (hf.2 hx) (hf.2 hy)]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
