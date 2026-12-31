module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Exhaust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Fixed
public import Mathlib.Tactic.Linarith

/-! Rotations about the time axis preserve every compact radial source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Physical


open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Set Matrix
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project)
open Boost.Radial (profile)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ θ : ℝ} {n : ℕ}

private theorem test (d : ℝ) (n k : ℕ) (y : Point 2) :
    (Radial.upper d n).cut k (turnMatrix θ *ᵥ y) = (Radial.upper d n).cut k y := by
  simp only [Upper.cut_apply,profile,Sphere.weight,curb,Stress.Geometry.interaction_radius,
    Stress.Geometry.radius_mulVec (turnMatrix_orthogonal θ)]
  rw [turnMatrix_time θ y]

private theorem value_turn (d : ℝ) (n k : ℕ) (w : Field 2) :
    value c ((Radial.upper d n).cut k) (turnField θ w) = value c ((Radial.upper d n).cut k) w := by
  let f := (Radial.upper d n).cut k
  change c * turnField θ w (componentTest 0 f) = c * w (componentTest 0 f)
  rw [turnField_apply]
  refine congrArg (c * w ·) (SchwartzMap.ext fun y => ?_)
  rw [turnTest_apply]
  erw [componentTest_apply,componentTest_apply]
  rw [show f (turnMatrix θ *ᵥ y) = f y from test d n k y]

variable (h : Keeps Q (turnField θ)) {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {x : Lp ℝ 2 Q.toMeasure}

include h in
theorem invariant (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (p : DensityReads hu (Planar.Recovery.Plane.future.indicator (profile (3-Δ) n)) x) :
    x ∘ turnField θ =ᵐ[Q.toMeasure] x := by
  let f := (Radial.upper (3-Δ) n).cut
  have ht : Tendsto (fun i => reading hu (f i)) atTop (𝓝 x) :=
    p.limit ⟨hΔ.1,by linarith only [hΔ.2]⟩ (Radial.upper (3-Δ) n).exhaust
  have he (i) : Lp.compMeasurePreserving _ h.preserving (reading hu (f i)) = reading hu (f i) := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ h.preserving).trans ?_
    refine (h.preserving.quasiMeasurePreserving.ae_eq_comp (reading_ae hu (f i))).trans ?_
    refine EventuallyEq.trans ?_ (reading_ae hu (f i)).symm
    exact .of_forall fun w => value_turn _ _ _ w
  have hj : Lp.compMeasurePreserving _ h.preserving x = x :=
    tendsto_nhds_unique (((Lp.isometry_compMeasurePreserving h.preserving).continuous.tendsto _).comp ht)
      (ht.congr fun i => (he i).symm)
  exact (Lp.coeFn_compMeasurePreserving x h.preserving).symm.trans (.of_eq (congrArg (fun y : Lp ℝ 2 Q.toMeasure => ⇑y) hj))

theorem turn (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (p : DensityReads hu (Planar.Recovery.Plane.future.indicator (profile (3-Δ) n)) x)
    {T : ℝ} (he : MemLp (fun w => Real.exp ((T • x : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure) :
    h.act (expVector he) = expVector he := by
  rw [expVector,h.act_project]
  refine congrArg (project Q) (Lp.ext ?_)
  have hi := invariant h hΔ p
  filter_upwards [h.lift_ae (Level.lift he),
    h.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae he),lift_ae he,
    h.preserving.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul T x),Lp.coeFn_smul T x,hi]
      with w h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Function.comp_apply,Pi.smul_apply] at h₁ h₂ h₄ h₅ h₆
  rw [h₁,h₂,h₃,h₄,h₅,h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Physical
end
