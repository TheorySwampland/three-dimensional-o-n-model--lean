module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Motion

/-! The operator inserted on the isolated copy is the
finite renewal lift at the actual point of the analytic arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

variable {curve : ℝ → Table.Map X₀.F.Tone}

def prepare (r : ℝ) (n : ℕ) (curve : ℝ → Table.Map X₀.F.Tone) (t : ℝ) :=
  duplicate X₀.F u r (X₀.arc n (curve t))

theorem prepare_base (h₀ : curve 0 = X₀.base) (x : Activity X₀.F u r) :
    prepare X₀ r n curve 0 x = (x,repeatAlong id (X₀.m.lift n) x.1) := by
  rw [prepare,h₀,X₀.arc_base,duplicate_apply]

theorem prepare_analytic (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    AnalyticAt ℝ (prepare X₀ r n curve) 0 := by
  have hh : AnalyticAt ℝ (X₀.arc n) (curve 0) := by rw [h₀]; exact X₀.arc_analytic n
  exact duplicate_analytic (r := r) (hh.comp ha)

theorem law {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Multi.Series V (Activity X₀.F u r))
    (g : Multi.Series (Pair X₀.F u r) (Activity X₀.F u r))
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    {J : V →L[ℝ] Sheet Site (Mass X₀.F u)}
    {S : Sheet Site (Mass X₀.F u) →L[ℝ] Sheet Site (Mass X₀.F u)}
    {R : Sector X₀.F u r →L[ℝ] Activity X₀.F u r} {b : ℝ}
    (hr : ‖R‖ ≤ b^(3-d)) (hi : ∀ x, f.terms 1 (fun _ => (0,x)) = (J x,0))
    (ht : ∀ x : Activity X₀.F u r, g.terms 1
      (fun _ => (0,x,repeatAlong id (X₀.m.lift n) x.1)) = Multi.linear S R x) :
    Multi.Law J S b d f.run (Multi.substitute g (prepare X₀ r n curve)) := by
  refine Multi.moving f g _ hi (prepare_analytic X₀ h₀ ha) hr fun x => ?_
  simp only [prepare_base X₀ h₀]
  exact ht x


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
