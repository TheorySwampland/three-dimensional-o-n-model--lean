module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cut
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One continuous Schwartz seminorm supplies a common area majorant
for both colors of the source and every localized test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Atlas (origin unit_pos)
open QFTInfra.Foundation (Point)
open Function (HasTemperateGrowth)
open scoped Classical

variable {ε : ℝ} {f : SpinTest 2}

private theorem reciprocal :
    HasTemperateGrowth (fun x : Point 2 => (Atlas.unit x ^ 3)⁻¹) := by
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Atlas.Space 3).comp
    ((1/2:ℝ) • Atlas.plane).hasTemperateGrowth
  have he : (fun x : Point 2 => (Atlas.unit x ^ 3)⁻¹) =
      (fun x : Atlas.Space => (1 + ‖x‖^2) ^ (3:ℝ)) ∘ ⇑((1/2:ℝ) • Atlas.plane) := by
    funext x
    rw [Function.comp_apply,_root_.smul_apply,norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/2),mul_pow,Atlas.plane_sq,
      Atlas.unit,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,← inv_pow,inv_div]
    congr 1
    ring
  exact he.symm ▸ h

private theorem growth (ε : ℝ) :
    HasTemperateGrowth (fun x : Point 2 => (ε * density x)⁻¹) := by
  have h := reciprocal.comp (HasTemperateGrowth.id'.sub (HasTemperateGrowth.const origin))
  have he : (fun x => (ε * density x)⁻¹) =
      (fun x => (ε * (surface.real Set.univ)⁻¹)⁻¹ * (Atlas.unit (x-origin)^3)⁻¹) := by
    funext x
    rw [density,jacobian,← mul_assoc,mul_inv]
  rw [he]
  exact (HasTemperateGrowth.const _).mul h

def reweight (ε : ℝ) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  SchwartzMap.smulLeftCLM _ (fun x => (ε * density x)⁻¹)

def sample (ε : ℝ) :=
  (SchwartzMap.toBoundedContinuousFunctionCLM ℝ _ _).comp (reweight ε)

def test (ε : ℝ) : Seminorm ℝ (SpinTest 2) :=
  (normSeminorm ℝ _).comp (sample ε).toLinearMap

theorem continuous_test (ε : ℝ) : Continuous (test ε) :=
  (sample ε).continuous.norm

theorem test_bound (hε : 0 < ε) (x : Point 2) :
    ‖f x‖ ≤ test ε f * (ε * density x) := by
  have h := (sample ε f).norm_coe_le_norm x
  change ‖reweight ε f x‖ ≤ test ε f at h
  have ht := mul_pos hε (density_pos x)
  rw [reweight,SchwartzMap.smulLeftCLM_apply_apply (growth ε),norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr ht).le,inv_mul_le_iff₀ ht,mul_comm] at h
  exact h

def Small (ε : ℝ) (f : SpinTest 2) := ∀ x, ‖f x‖ ≤ ε*density x

theorem small (hε : 0 < ε) (h : test ε f ≤ 1) : Small ε f :=
  fun x => (test_bound hε x).trans
    (mul_le_of_le_one_left (mul_pos hε (density_pos x)).le h)

theorem Small.cut (h : Small ε f) (s : Atlas.Resolution) (N : ℕ) (j : Fin (s.count N)) :
    Small ε (s.cut N j f) := fun x => (s.cut_bound N j f x).trans (h x)

theorem Small.component (h : Small ε f) (x : Point 2) (c : Fin 2) :
    |f x c| ≤ ε*density x :=
  (PiLp.norm_apply_le (f x) c).trans (h x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
