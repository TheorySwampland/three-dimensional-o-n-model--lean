module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Geometry.Height
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The height under stereographic area has constant density.
The overall unit of area will cancel between complementary caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere

open MeasureTheory Filter Real Set Metric
open EuclideanGeometry (inversion inversion_eq_center inversion_injective
  inversion_involutive hasFDerivAt_inversion)
open scoped Topology InnerProductSpace

variable {z w : ℂ} {R θ : ℝ}

private theorem north_injective : InjOn north (Ioi 0) := by
  intro x hx y hy he
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  apply (sq_eq_sq₀ hx'.le hy'.le).mp
  rw [north,north,div_eq_div_iff (by positivity) (by positivity)] at he
  linarith only [he]

private theorem north_image : north '' Ioi 0 = Ioo (-1) 1 := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' : 0 < x := hx
    rw [north,mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> linarith only [sq_pos_of_pos hx']
  intro hz
  let a := 4*(1-z)/(1+z)
  have hp : 0 < 1+z := by linarith only [hz.1]
  have hm : 0 < 1-z := sub_pos.mpr hz.2
  have ha : 0 < a := by unfold a; positivity
  refine ⟨sqrt a,sqrt_pos.mpr ha,?_⟩
  rw [north,sq_sqrt ha.le,div_eq_iff (by positivity)]
  unfold a
  field_simp
  ring

private theorem north_deriv (r : ℝ) :
    HasDerivAt north (-(r * (4/(4+r^2))^2)) r := by
  have h := (hasDerivAt_id' r).pow 2
  have he := ((hasDerivAt_const r (4:ℝ)).sub h).div ((hasDerivAt_const r (4:ℝ)).add h)
    (by change 4+r^2 ≠ 0; positivity)
  convert he using 1
  · rfl
  simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

def area := (volume : Measure ℂ).real (ball 0 1)

theorem mean_north (F : ℝ → ℝ) :
    mean (fun z => F (north ‖z‖)) = 2 * area * ∫ x in Ioo (-1:ℝ) 1, F x := by
  let f (r : ℝ) := (4/(4+r^2))^2 * F (north r)
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hd (r : ℝ) (_ : r ∈ Ioi 0) := (north_deriv r).hasDerivWithinAt (s := Ioi 0)
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd north_injective F
  rw [north_image] at he
  change (∫ z : ℂ, f ‖z‖) = _
  have hi : (∫ z : ℂ, f ‖z‖) = (2:ℕ) • area • ∫ r in Ioi (0:ℝ), r • f r := by
    simpa only [hdim,area,Nat.reduceSub,pow_one] using integral_fun_norm_addHaar (volume : Measure ℂ) f
  rw [hi,he,nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul,← mul_assoc]
  apply congrArg (2*area * ·)
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hp : 0 < r := hr
  dsimp only [f]
  rw [smul_eq_mul,smul_eq_mul,abs_neg,abs_of_nonneg (by positivity),mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere
end
