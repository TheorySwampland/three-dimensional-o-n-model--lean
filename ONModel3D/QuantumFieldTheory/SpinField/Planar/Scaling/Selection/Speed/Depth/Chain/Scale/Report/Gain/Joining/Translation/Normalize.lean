module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Normalize

/-! Changing the magnetic unit preserves the information and the difference estimate on the normalized reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Critical NonGaussian Stress.Fixed
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing (jump continuous_jump)
open Recovery.Smooth.Exterior
open scoped BoundedContinuousFunction
open scoped Classical Topology

open QFTInfra.Foundation
open Equator.Rigid (normalizedLaw)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Q : FieldLaw 2} {p : RealTest} {b K : ℕ} {D : ℝ}

theorem local_unit (c : ℝ) (V : Set (Point 2)) :
    @Measurable (Field 2) (Field 2) (information V) (information V) (fun ω => c • ω) := by
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := information V
  apply Measurable.of_eval
  intro f
  exact (evaluate (U := V) f.property).const_mul c

theorem Decay.scale (h : Decay Q b K D) (c : ℝ) :
    Decay (Q.map fun ω => c • ω) b K D := by
  intro r s L hr hl a ha F G M hf hg hx hy
  let R := fun ω : Field 2 => c • ω
  have hm : Measurable R := (continuous_const_smul c).measurable
  have he : pairing (Q.map R) F G = pairing Q (F ∘ R) (G ∘ R) := by
    funext x
    have hu := (hf.mono (information_le _) le_rfl).comp (Meet.Restart.measurable_shift x)
    have hv := hg.mono (information_le _) le_rfl
    rw [pairing,ProbabilityMeasure.toMeasure_map,
      integral_map (f := fun ω => F (Meet.Restart.shift x ω) * G ω)
        hm.aemeasurable (hu.mul hv).aestronglyMeasurable]
    rfl
  rw [he]
  exact h r s L hr hl a ha _ _ M (hf.comp (local_unit c _)) (hg.comp (local_unit c _))
    (fun _ => hx _) (fun _ => hy _)

theorem normalized_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hq : Q ∈ clusterLaws ν S p) (b : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ Decay (normalizedLaw Q) b K D := by
  obtain ⟨K,hK,D,hD,hd⟩ := cluster_decay hν hS hp hq b
  exact ⟨K,hK,D,hD,hd.scale _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
