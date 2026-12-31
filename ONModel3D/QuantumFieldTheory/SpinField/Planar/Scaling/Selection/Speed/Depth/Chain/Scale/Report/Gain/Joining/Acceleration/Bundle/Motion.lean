module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Local

/-! Keep two copies of the singleton input. The isolated
copy receives the analytic radial replacement. The other
copy is merged in its original child coordinates. -/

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

abbrev Pair (F : Frame κ) (u r : ℝ) := Activity F u r × Sheet Site (Mass F u)

def repeatL (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (G →L[ℝ] G) →L[ℝ] Sheet Site G →L[ℝ] Sheet Site G :=
  LinearMap.mkContinuous
    { toFun := repeatAlong id
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl) }
    1 (fun T => by rw [one_mul]; exact repeat_bound id T)

def duplicate (F : Frame κ) (u r : ℝ) (T : Mass F u →L[ℝ] Mass F u) :
    Activity F u r →L[ℝ] Pair F u r :=
  (ContinuousLinearMap.inl ℝ _ _) + (ContinuousLinearMap.inr ℝ _ _).comp
    ((repeatL _ T).comp (fst ℝ _ _))

theorem duplicate_apply (T : Mass F u →L[ℝ] Mass F u) (x : Activity F u r) :
    duplicate F u r T x = (x,repeatAlong id T x.1) := by
  change (x,0) + (0,repeatAlong id T x.1) = _
  exact Prod.ext (add_zero x) (zero_add _)

theorem duplicate_analytic {f : ℝ → Mass F u →L[ℝ] Mass F u}
    (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (fun t => duplicate F u r (f t)) 0 :=
  analyticAt_const.add (Slot.analytic_comp analyticAt_const
    (Slot.analytic_comp (((repeatL (Mass F u)).analyticAt (f 0)).comp hf) analyticAt_const))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
