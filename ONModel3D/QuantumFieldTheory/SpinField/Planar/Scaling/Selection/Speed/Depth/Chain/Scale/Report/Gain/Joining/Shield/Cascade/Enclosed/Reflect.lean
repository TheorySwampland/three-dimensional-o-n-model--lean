module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Island
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Reflection

/-! Translation after reflection moves the unreflected input by the linear image of the translation. This keeps both moving parameters in one continuous test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Strong
open Planar.Recovery (location)
open Stress.Fixed
open scoped Classical Topology

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {b r R : Spacing} {x c : Point 2} {X : Field 2 → ℝ} {m : ℕ}

open Letter.Packet.Field
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Recovery.Letter.Restart.Symmetry (point_linear)
open Meet.Restart.Tagged.Omit (rotate spatial)

variable {U : Set (Point 2)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2}

theorem island_eq (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (x : Point 2) (X : Field 2 → ℝ) (σ : SpinConfiguration 2) :
    island S z b x X σ = X (Annulus.move (-(location b (snap b x))) (sample S z b σ)) := by
  have e : location b (-snap b x) = -location b (snap b x) := by
    funext i
    simp [location]
  have h := sample_move hS z b (-snap b x) σ
  rw [e] at h
  exact congrArg X h

theorem shifted_reflect (u : ℝ) (v : Point 2) (ω : Field 2) :
    Annulus.move v (reflect u ω) =
      rotate flip (Annulus.move (offset u + point_linear flip v) ω) := by
  apply ContinuousLinearMap.ext
  intro f
  change ω (reverseTest u (SchwartzMap.compSubConstCLM ℝ v f)) =
    ω (SchwartzMap.compSubConstCLM ℝ (offset u + point_linear flip v) (spatial flip f))
  refine congrArg ω (SchwartzMap.ext fun y => ?_)
  change f ((point_linear flip).symm (y - offset u) - v) =
    f ((point_linear flip).symm (y - (offset u + point_linear flip v)))
  rw [← sub_sub,map_sub _ (y - offset u) (point_linear flip v),
    LinearIsometryEquiv.symm_apply_apply]

theorem moving_reflect (hx : Exterior.Cylinder U X) :
    Continuous (fun s : Field 2 × (Point 2 × ℝ) =>
      X (Annulus.move s.2.1 (reflect s.2.2 s.1))) := by
  have hr : Continuous (fun q : Field 2 × Point 2 => X (rotate flip (Annulus.move q.2 q.1))) := by
    obtain ⟨d,P,rfl⟩ := hx
    exact P.continuous.comp (continuous_pi fun i => test_move (spatial flip i.val.val))
  have ho : Continuous offset := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 2
    · simp only [offset,ite_eq_left hi]
      exact continuous_const.mul continuous_id
    simp only [offset,ite_eq_right hi]
    exact continuous_const
  simp only [shifted_reflect]
  exact hr.comp (continuous_fst.prodMk ((ho.comp continuous_snd.snd).add
    ((point_linear flip).continuous.comp continuous_snd.fst)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
