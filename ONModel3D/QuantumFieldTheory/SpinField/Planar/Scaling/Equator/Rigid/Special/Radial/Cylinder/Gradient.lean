module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Boundary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The stress density on each face in the coordinates of the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

open QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge Decays)

def current (T : Point 2 → Tensor) (V : Point 2 → Point 2) (y : Point 2) (i : Fin 3) : ℝ :=
  ∑ j, V y j * T y i j

def below (T : Point 2 → Tensor) (V : Point 2 → Point 2) (s τ : ℝ) (z : ℂ) :=
  current T V (point (s-τ) z)

def above (T : Point 2 → Tensor) (V : Point 2 → Point 2) (s τ : ℝ) (z : ℂ) :=
  current T V (point (s+τ) z)

variable {s q d τ : ℝ} {T : Point 2 → Tensor} {V : Point 2 → Point 2}

private theorem gradient (s q : ℝ) (hd : 0 < d) (y v : Point 2) :
    fderiv ℝ (χ s q d) y v =
      height d (y 2 - s) * fderiv ℝ (plateAt q) (transverse y) (transverse v) +
      (pulse d (-(y 2-s)) - pulse d (y 2-s)) * v 2 * plateAt q (transverse y) := by
  let π : Point 2 →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 1).prod (ContinuousLinearMap.proj 0))
  let t : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have ht : HasFDerivAt (fun x : Point 2 => x 2 - s) t y := t.hasFDerivAt.sub_const s
  have h₁ := ((plateAt_smooth q).differentiable (by simp) (π y)).hasFDerivAt.comp y π.hasFDerivAt
  have h₂ := (height_deriv hd (y 2-s)).hasFDerivAt.comp y ht
  have he : HasFDerivAt (χ s q d) _ y := h₁.mul h₂
  rw [he.fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_apply,smul_eq_mul]
  change plateAt q (transverse y) * (v 2 * _) + height d (y 2-s) *
    fderiv ℝ (plateAt q) (transverse y) (transverse v) = _
  ring

private theorem formula (s q : ℝ) (hd : 0 < d) (t : ℝ) (z : ℂ) :
    let F := current T V (point t z)
    density T V (χ s q d) (point t z) =
      height d (t-s) * (fderiv ℝ (plateAt q) z Complex.I * F 0 +
        fderiv ℝ (plateAt q) z 1 * F 1) +
      (pulse d (-(t-s)) - pulse d (t-s)) * (plateAt q z * F 2) := by
  let y := point t z
  have h : density T V (χ s q d) y =
      ∑ i, fderiv ℝ (χ s q d) y (QFTInfra.CFT.axis i) * current T V y i := by
    simp only [density,current,Finset.mul_sum,mul_assoc]
  have h₀ : transverse (QFTInfra.CFT.axis 0) = Complex.I := by
    apply Complex.ext <;> simp [transverse,QFTInfra.CFT.axis]
  have h₁ : transverse (QFTInfra.CFT.axis 1) = 1 := by
    apply Complex.ext <;> simp [transverse,QFTInfra.CFT.axis]
  have h₂ : transverse (QFTInfra.CFT.axis 2) = 0 := by
    apply Complex.ext <;> simp [transverse,QFTInfra.CFT.axis]
  have hz : transverse y = z := rfl
  have ht : y 2 = t := rfl
  dsimp only
  rw [h,Fin.sum_univ_three,gradient s q hd,gradient s q hd,gradient s q hd,h₀,h₁,h₂,
    hz,ht,map_zero]
  have haxis (i : Fin 3) : (QFTInfra.CFT.axis i : Point 2) 2 = if 2 = i then 1 else 0 := by
    simp [QFTInfra.CFT.axis,Pi.single_apply]
  simp only [haxis,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    ↓reduceIte]
  ring

theorem density_zero (hd : 0 < d) {t : ℝ} (ht : 9*d/8 ≤ |t-s|) (z : ℂ) :
    density T V (χ s q d) (point t z) = 0 := by
  rw [formula s q hd,height_zero hd ht,zero_mul,zero_add]
  rcases le_total 0 (t-s) with h | h
  · rw [abs_of_nonneg h] at ht
    rw [pulse_hi hd ht,pulse_lo hd (by linarith),sub_self,zero_mul]
  · rw [abs_of_nonpos h] at ht
    rw [pulse_hi hd ht,pulse_lo hd (h.trans hd.le),sub_self,zero_mul]

theorem density_below (hd : 0 < d) (ht : 0 < τ) (z : ℂ) :
    density T V (χ s q d) (point (s-τ) z) =
      height d τ • edge q (below T V s) τ z + pulse d τ • (plateAt q z • below T V s τ z 2) := by
  rw [formula s q hd]
  simp only [edge,below,smul_eq_mul,show s-τ-s = -τ by ring,neg_neg,
    pulse_lo hd (by linarith : -τ ≤ d),sub_zero,height]
  ring

theorem density_above (hd : 0 < d) (ht : 0 < τ) (z : ℂ) :
    density T V (χ s q d) (point (s+τ) z) =
      height d τ • edge q (above T V s) τ z - pulse d τ • (plateAt q z • above T V s τ z 2) := by
  rw [formula s q hd]
  simp only [edge,above,smul_eq_mul,add_sub_cancel_left,
    pulse_lo hd (by linarith : -τ ≤ d)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
