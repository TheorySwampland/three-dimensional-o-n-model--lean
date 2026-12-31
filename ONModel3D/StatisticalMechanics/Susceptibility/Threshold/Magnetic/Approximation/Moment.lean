module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Approximation.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Commute
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Projection.Moment

/-! At every temperature the odd projection commutes with the Gibbs
update. The sixth-moment contraction uses only spin reversal on the
observed region and spatial reflection of the cube. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open QuantumFieldTheory.SpinField.Planar.Stress.Fixed
open Construction.Displacement
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd (moment)
open PhaseDiagram (rotateConfig)

variable {X : Observable} {β : ℝ} {r : ℕ}

local notation "N" => rotateConfig (N := 2) (LinearIsometryEquiv.neg ℝ)

private theorem reverse_bounded (hb : IsBoundedObservable X) : IsBoundedObservable (X ∘ N) := by
  obtain ⟨hm,C,hC⟩ := hb
  exact ⟨hm.comp (N).measurable, C, fun _ => hC _⟩

theorem wall_project (hb : IsBoundedObservable X) (t : ℕ) :
    wall β t (project X) = project (wall β t X) := by
  have hn := reverse_bounded hb
  have hh := (hb.sub hn).smul (1/2:ℝ)
  have hf : IsBoundedObservable (Fold.flip ((1/2:ℝ) • (X - X ∘ N))) := hh.reindex Fold.M
  rw [project, wall_smul, Fold.skew, wall_sub hh hf, wall_point hh hf, wall_smul,
    wall_sub hb hn, wall_rotate hb _ hn]
  rfl

theorem project_moment (hb : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    moment β r (project X) ≤ moment β r X := by
  have hn := reverse_bounded hb
  have he : moment β r (X ∘ N) = moment β r X := by
    refine QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.integral_freeCube_rotate
      (Odd.bounded_pow hb 6).1 ?_ (LinearIsometryEquiv.neg ℝ)
    exact fun _ _ h => congrArg (fun z : ℝ => |z| ^ 6)
      ((dependsOn_box_mono (by omega : r ≤ 2*r) hs) h)
  have hh := (hb.sub hn).smul (1/2:ℝ)
  refine (Projection.skew_moment r hh).trans (half_le hb hn hh ?_ he)
  intro σ
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2), Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left (abs_sub ..) (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
