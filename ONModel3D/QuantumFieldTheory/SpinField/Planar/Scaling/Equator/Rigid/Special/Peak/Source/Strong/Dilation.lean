module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The product of the two chart factors exactly cancels the
sixth power of the changed separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Motion (LengthPair Carries)
open scoped Topology
open scoped Classical

open Motion (mapped multiplier unitField)

def scaled (P : LengthPair) (d T : ℝ) :=
  localKernel (T^(1/d)) (constantKernel (unitField P d) T)

def ratio (L : ℝ) (x : Point 2) (u : ℝ) :=
  1 + u * quadratic (L⁻¹ • x)

variable {P : LengthPair} {T d u : ℝ} {x : Point 2}

theorem ratio_pos (L : ℝ) (x : Point 2) (hu : 0 ≤ u) : 0 < ratio L x u :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu (quadratic_nonneg _))

theorem dilation (hc : Dilates P) (hT : 0 < T) (d : ℝ) (hx : x ≠ 0) (hu : 0 ≤ u) :
    let L := T^(1/d)
    P (logSize L (u • L⁻¹ • x)) 0 ((ratio L x u)⁻¹ • x) =
      ratio L x u ^ 6 * scaled P d T x := by
  intro L
  let z := L⁻¹ • x
  let t := origin L z
  have hL : 0 < L := rpow_pos_of_pos hT _
  have hz : z ≠ 0 := smul_ne_zero (inv_ne_zero hL.ne') hx
  have ha := ratio_pos L x hu
  have hm (y : Point 2) : multiplier t 1 (-z) u y =
      L / Motion.denominator z y u := by
    rw [multiplier,chart_at,chart_size hL]
  have h₀ : multiplier t 1 (-z) u 0 = L := by rw [Motion.multiplier_zero,chart_size hL]
  have h₁ : multiplier t 1 (-z) u z = L / (ratio L x u)^2 := by
    rw [hm,Motion.denominator_self]; rfl
  have he := hc t (-z) u _ _ (original d T) (shifted hT d u z)
    0 z hz.symm (h₀.symm ▸ hL) (h₁.symm ▸ div_pos hL (pow_pos ha _))
  have hh : mapped t 1 (-z) u z = (ratio L x u)⁻¹ • x := by
    rw [mapped,chart_at,chart_size hL,Motion.path_self]
    exact (smul_comm L (ratio L x u)⁻¹ z).trans
      (congrArg ((ratio L x u)⁻¹ • ·) (smul_inv_smul₀ hL.ne' x))
  rw [Motion.mapped_zero,hh,h₀,h₁] at he
  rw [he]
  change L⁻¹^3 * (L / ratio L x u ^ 2)⁻¹^3 * _ =
    ratio L x u ^ 6 * (P _ 0 z / L^6)
  field_simp

theorem inner (hc : Dilates P) (hT : 0 < T) (d : ℝ) (hx : x ≠ 0) :
    scaled P d T x = P (logSize (T^(1/d)) 0) 0 x := by
  simpa only [ratio,zero_mul,add_zero,inv_one,one_smul,zero_smul,one_pow,one_mul]
    using (dilation hc hT d hx (le_refl (0:ℝ))).symm

theorem weighted (hc : Dilates P) (hT : 0 < T) (d : ℝ) (hx : x ≠ 0) (hu : 0 ≤ u) :
    let L := T^(1/d)
    let y := (ratio L x u)⁻¹ • x
    radius x ^ 6 * |scaled P d T x| =
      radius y ^ 6 * |P (logSize L (u • L⁻¹ • x)) 0 y| := by
  intro L y
  have ha := ratio_pos L x hu
  unfold y
  rw [dilation hc hT d hx hu,abs_mul,abs_of_pos (pow_pos ha _),
    Stress.Geometry.radius_smul (inv_nonneg.mpr ha.le)]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
