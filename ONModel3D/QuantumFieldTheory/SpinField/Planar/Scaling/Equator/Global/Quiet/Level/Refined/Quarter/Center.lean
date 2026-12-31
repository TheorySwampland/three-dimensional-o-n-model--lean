module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.FieldSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The squared norm of the centered even part of the turned
source is a two-sided covariance. It is taken in the magnetic
Hilbert space, before the physical embedding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Critical Critical.Interaction Filter MeasureTheory Real
open NonGaussian (betaChi)
open Recovery.Plane (future vacuum project vacuum_ae mirror_preserving space)
open Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology ComplexInnerProductSpace

variable {Q : FieldLaw 2} {X Y f g : Field 2 → ℝ} {m : ℝ}

theorem cosh_mem (hp : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hm : MemLp (fun w => exp (-X w)) 2 Q.toMeasure) :
    MemLp (fun w => cosh (X w)) 2 Q.toMeasure := by
  simpa only [Real.cosh_eq,div_eq_inv_mul,Pi.add_apply] using (hp.add hm).const_mul (2:ℝ)⁻¹

theorem center (hf : MemLp f 2 Q.toMeasure) (m : ℝ) :
    MemLp (fun w => f w - m) 2 Q.toMeasure := hf.sub (memLp_const _)

theorem cosh_wave (hp : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hm : MemLp (fun w => exp (-X w)) 2 Q.toMeasure) (m : ℝ) :
    project Q (Level.lift (center (cosh_mem hp hm) m)) =
      ((2:ℂ)⁻¹) • (expVector hp + expVector hm) - (m:ℂ) • vacuum Q := by
  have he : Level.lift (center (cosh_mem hp hm) m) =
      ((2:ℂ)⁻¹) • (Level.lift hp + Level.lift hm) - (m:ℂ) • (vacuum Q).val := by
    apply Lp.ext
    filter_upwards [lift_ae (center (cosh_mem hp hm) m),lift_ae hp,lift_ae hm,vacuum_ae Q,
      Lp.coeFn_sub (((2:ℂ)⁻¹) • (Level.lift hp + Level.lift hm)) ((m:ℂ) • (vacuum Q).val),
      Lp.coeFn_smul ((2:ℂ)⁻¹) (Level.lift hp + Level.lift hm),
      Lp.coeFn_smul (m:ℂ) (vacuum Q).val,Lp.coeFn_add (Level.lift hp) (Level.lift hm)]
      with w h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    refine h₁.trans ?_
    simp only [h₅,Pi.sub_apply,h₆,h₇,Pi.smul_apply,h₈,Pi.add_apply,h₂,h₃,h₄,
      smul_eq_mul,Real.cosh_eq]
    push_cast
    ring
  have hv : project Q (vacuum Q).val = vacuum Q :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (vacuum Q).property)
  rw [he,map_sub,map_smul,map_smul,map_add,hv,expVector,expVector]

private theorem covariance (hf : MemLp f 2 Q.toMeasure) (hg : MemLp g 2 Q.toMeasure)
    (hm : (∫ w, f w ∂Q.toMeasure) = m) :
    (∫ w, (g w-m)*(f w-m) ∂Q.toMeasure) =
      (∫ w, f w*g w ∂Q.toMeasure) -
        (∫ w, f w ∂Q.toMeasure)*(∫ w, g w ∂Q.toMeasure) := by
  have hu := hf.integrable (by norm_num)
  have hv := hg.integrable (by norm_num)
  have hh : (fun w => (g w-m)*(f w-m)) =
      fun w => (f w*g w - m*g w) - (m*f w - m*m) := by funext w; ring
  have hi : Integrable (fun w => f w*g w) Q.toMeasure := hf.integrable_mul hg
  have h₁ : Integrable (fun w => f w*g w - m*g w) Q.toMeasure := hi.sub (hv.const_mul m)
  have h₂ : Integrable (fun w => m*f w - m*m) Q.toMeasure :=
    (hu.const_mul m).sub (integrable_const _)
  rw [hh,integral_sub h₁ h₂,integral_sub hi (hv.const_mul m),
    integral_sub (hu.const_mul m) (integrable_const (m*m)),
    integral_const_mul,integral_const_mul,integral_const,hm]
  simp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {b : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing b) (hl : Tendsto (fun n => law ν S z (b n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn

theorem centered_sq (hp : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hm : MemLp (fun w => exp (-X w)) 2 Q.toMeasure)
    (hx : AEStronglyMeasurable[info future] X Q.toMeasure)
    (hy : Y =ᵐ[Q.toMeasure] fun w => X (zeroMirror w))
    (he : (∫ w, cosh (X w) ∂Q.toMeasure) = m) :
    ‖((2:ℂ)⁻¹) • (expVector hp + expVector hm) - (m:ℂ) • vacuum Q‖^2 =
      (∫ w, cosh (X w)*cosh (Y w) ∂Q.toMeasure) -
        (∫ w, cosh (X w) ∂Q.toMeasure)*(∫ w, cosh (Y w) ∂Q.toMeasure) := by
  have h₁ := cosh_mem hp hm
  have h₂ : MemLp (fun w => cosh (Y w)) 2 Q.toMeasure := by
    refine (memLp_congr_ae ?_).mp (h₁.comp_measurePreserving (mirror_preserving hν hS hl))
    filter_upwards [hy] with w hw
    exact congrArg cosh hw.symm
  have hc := (continuous_cosh.comp_aestronglyMeasurable hx).sub
    (aestronglyMeasurable_const (b := m))
  rw [← cosh_wave,project_sq hν hS ha hl hn _ hc,← covariance h₁ h₂ he]
  refine integral_congr_ae ?_
  filter_upwards [hy] with w hw
  rw [hw]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
