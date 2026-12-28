module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Substitution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Removal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The real part of the magnetic two-point kernel

On each inversion region the sign of the interval between two points
is unchanged. Thus the real timelike boundary factor and both powers
of the scale cancel in the quadratic form of the inverted window.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion

open Critical Critical.Reconstruction QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom MeasureTheory
open UniqueCFT.Diamond (minkowski)
open scoped Real

variable (past : Bool) {x y : Point 2}

theorem separation (hx : minkowski x x ≠ 0) (hy : minkowski y y ≠ 0) :
    minkowski (point past x - point past y) (point past x - point past y) =
      minkowski (x-y) (x-y) / (minkowski x x * minkowski y y) := by
  have hs (u v : Point 2) :
      minkowski (u-v) (u-v) = minkowski u u + minkowski v v - 2 * minkowski u v := by
    simp only [minkowski, Pi.sub_apply]
    ring
  have ht : minkowski (turn past x) (turn past y) = minkowski x y := by
    cases past
    · simp [turn, timeMirror_apply, timeReflection, minkowski]
    · rfl
  rw [hs, hs x y, point_interval, point_interval, point, point,
    UniqueCFT.Diamond.minkowski_smul, UniqueCFT.Diamond.minkowski_comm (turn past x),
    UniqueCFT.Diamond.minkowski_smul, UniqueCFT.Diamond.minkowski_comm (turn past y), ht]
  field_simp
  ring

/-- With real smearing the two time orders contribute the same cosine. -/
def realKernel (Δ c : ℝ) (x y : Point 2) : ℝ :=
  let r := minkowski (x-y) (x-y)
  c * (if 0 < r then Real.cos (π * Δ) else 1) * |r| ^ (-Δ)

theorem cancel (Δ c : ℝ) (hp : 0 < minkowski x x * minkowski y y) :
    |minkowski x x| ^ (-Δ) * (|minkowski y y| ^ (-Δ) *
      realKernel Δ c (point past x) (point past y)) = realKernel Δ c x y := by
  have hx := left_ne_zero_of_mul hp.ne'
  have hy := right_ne_zero_of_mul hp.ne'
  have h₁ := Real.rpow_pos_of_pos (abs_pos.mpr hx) (-Δ)
  have h₂ := Real.rpow_pos_of_pos (abs_pos.mpr hy) (-Δ)
  simp only [realKernel, separation past hx hy, lt_div_iff₀ hp, zero_mul, abs_div]
  rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _), abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {Δ c : ℝ}

def density (Δ c : ℝ) (f : RealTest) (p : Point 2 × Point 2) : ℝ :=
  f p.1 * (f p.2 * realKernel Δ c p.1 p.2)

def Quadratic (J : JointField 2 E (Fin 2)) (Δ c : ℝ) : Prop :=
  ∀ f : RealTest, HasCompactSupport ⇑f → Integrable (density Δ c f) ∧
    ‖leg J 0 f‖ ^ 2 = ∫ p, density Δ c f p

theorem Quadratic.controls (hq : Quadratic J Δ c) :
    Band.Controls J region (fun p => |realKernel Δ c p.1 p.2|) := by
  intro f hf
  obtain ⟨hi, he⟩ := hq f hf.1
  have h : Band.envelope (fun p => |realKernel Δ c p.1 p.2|) f =
      fun p => |density Δ c f p| := by
    funext p
    simp only [Band.envelope, density, abs_mul]
    ring
  rw [h, he]
  exact ⟨hi.abs, integral_mono hi hi.abs (fun _ => le_abs_self _)⟩

private theorem iterated {g : RealTest} (hi : Integrable (density Δ c g)) :
    (∫ p, density Δ c g p) = ∫ x, g x * ∫ y, g y * realKernel Δ c x y := by
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp only [density, integral_const_mul]

/-- The same sign condition holds on each of the three open pieces. -/
theorem Quadratic.norm (hq : Quadratic J Δ c)
    {f : RealTest} (hf : Inside region f) (h : ∀ x ∈ tsupport ⇑f, minkowski x x ≠ 0)
    (hs : ∀ x ∈ tsupport ⇑f, ∀ y ∈ tsupport ⇑f, 0 < minkowski x x * minkowski y y) :
    ‖leg J 0 (window past Δ hf h)‖ = ‖leg J 0 f‖ := by
  let g := window past Δ hf h
  obtain ⟨hi, he⟩ := hq f hf.1
  obtain ⟨hj, he'⟩ := hq g (compact past Δ hf h)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [he', he, iterated hj, iterated hi]
  have ho := window_integral past Δ hf h (fun x => ∫ y, g y * realKernel Δ c x y)
  simp only [smul_eq_mul] at ho
  rw [ho]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hi' := window_integral past Δ hf h (fun y => realKernel Δ c (point past x) y)
  simp only [smul_eq_mul] at hi'
  dsimp only [g]
  rw [hi', ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases hx : x ∈ tsupport ⇑f
  · by_cases hy : y ∈ tsupport ⇑f
    · dsimp only
      rw [← cancel past Δ c (hs _ hx _ hy)]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
end
