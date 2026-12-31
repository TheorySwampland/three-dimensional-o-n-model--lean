module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Center
import Mathlib.Tactic.Ring

/-! On the magnetic plane the centered projection of a scalar
wave is the projected centered hyperbolic cosine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm

open Critical MeasureTheory Real Filter
open Planar.Recovery.Plane (project space vacuum_ae)
open Cap.Scalar (Test)
open Level.Even.Sign (antipode)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c : ℝ} (k : Keeps Q antipode) (a : Test Q c)

local notation "Ω" => Planar.Recovery.Plane.vacuum Q
local notation "v" => Level.value c a.f

def mean := ∫ w, cosh (v w) ∂Q.toMeasure

include k

theorem negative : MemLp (fun w => exp (-v w)) 2 Q.toMeasure := by
  simpa only [Test.reverse,Test.minus_value] using (a.reverse k).finite

theorem minus : expVector (negative k a) = k.act a.wave := by
  rw [← Test.reverse_wave]
  exact expVector_congr _ _ (.of_forall fun w => (Test.minus_value a.f w).symm)

theorem square : MemLp (fun w => cosh (v w)) 2 Q.toMeasure :=
  Quarter.cosh_mem a.finite (negative k a)

theorem moment :
    ⟪Ω,a.wave⟫_ℂ = (mean a : ℂ) := by
  have hh := Quarter.cosh_wave a.finite (negative k a) 0
  rw [minus k a,Complex.ofReal_zero,zero_smul,sub_zero] at hh
  have he : ⟪Ω,project Q (Level.lift (Quarter.center (square k a) 0))⟫_ℂ = ⟪Ω,a.wave⟫_ℂ := by
    have hu : ⟪Ω,k.act a.wave⟫_ℂ = ⟪Ω,a.wave⟫_ℂ := by
      simpa only [k.act_vacuum] using k.act.inner_map_map Ω a.wave
    rw [hh]
    change (innerSL ℂ Ω) ((2:ℂ)⁻¹ • (a.wave+k.act a.wave)) = _
    rw [map_smul,map_add]
    change (2:ℂ)⁻¹ * (⟪Ω,a.wave⟫_ℂ + ⟪Ω,k.act a.wave⟫_ℂ) = _
    rw [hu]
    ring
  rw [← he,project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,L2.inner_def,mean,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [vacuum_ae Q,lift_ae (Quarter.center (square k a) 0)] with w hw ht
  rw [hw,ht]
  simp

theorem projected :
    project Q (Level.lift (Quarter.center (square k a) (mean a))) = Scalar.part k a.wave := by
  rw [Scalar.part,moment k a]
  exact (Quarter.cosh_wave a.finite (negative k a) (mean a)).trans
    (by rw [minus k a]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm
