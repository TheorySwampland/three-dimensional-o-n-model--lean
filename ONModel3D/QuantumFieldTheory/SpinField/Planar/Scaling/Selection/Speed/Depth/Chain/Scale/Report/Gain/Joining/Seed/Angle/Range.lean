module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Redraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Local
import Mathlib.Tactic.Linarith

/-! Fine updates leave each grouped read inside a mother-cell window.
In particular the estimate is uniform in the reference report at
sites where the entire window has been resampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m R u n t ℓ r : ℕ} {M : ℝ}

namespace Chart

variable (c : Chart A L m R u n t ℓ)

open Block (width)
open Recovery.Layer.Band.Tree (index_iff)
open Reflect.Trial (ConeRead Past stage_full cone_large cone_size)
variable {d : ℕ} {i : Site}

private theorem lift_window {b : ℕ} (h : Trace.window d i ⊆ box b) :
    Trace.window (d*width m) (width m • i) ⊆ box (combine b m) :=
  fun _ hj => index_iff.mp (h (Draw.parent hj (Trace.window_self _ _) le_rfl))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem lift_agreement {x z : Word (Word A m) R}
    (h : ∀ j ∈ Trace.window d i, Carrier.extend x j = Carrier.extend z j) :
    ∀ j ∈ Trace.window (d*width m) (width m • i),
      Carrier.extend (flat x) j = Carrier.extend (flat z) j := by
  intro j hj
  by_cases ht : j ∈ box (combine R m)
  · exact flat_eq ht (h _ (Draw.parent hj (Trace.window_self _ _) le_rfl))
  rw [Carrier.extend,dite_eq_right ht,Carrier.extend,dite_eq_right ht]

include c in
theorem room_for_cone (hd : 64*ℓ^4 ≤ d) : 3*ℓ+m+(t+1)^3*t ≤ d*width m := by
  have h₁ : 1 ≤ ℓ := (by decide : 1 ≤ 8).trans c.large
  have h₂ := cone_size h₁ c.short hd
  have h₃ := Nat.mul_le_mul_right m (show 1 ≤ d by omega)
  unfold width
  nlinarith only [h₂,h₃]

theorem local_mean (hd : 64*ℓ^4 ≤ d) (hw : Trace.window d i ⊆ box R)
    {F : Word (Word A m) R → Ω → ℝ} (hf : ∀ x, IsBoundedObservable (F x))
    (hl : ∀ x y (σ τ : Ω), (∀ j ∈ Trace.window d i, Carrier.extend x j = Carrier.extend y j) →
      (∀ w, index 0 L w ∈ Trace.window (3*ℓ+m) (width m • i) → σ w = τ w) → F x σ = F y τ) :
    Restricted i d u (fun x z => ∫ σ, F x σ ∂(c.newLaw x z).toMeasure) := by
  intro x y z a hx hz
  have he : F x = F y := funext fun σ => hl _ _ _ _ hx (fun _ _ => rfl)
  have hs : ConeRead L (combine u m) t (d*width m) (width m • i) (F x) := fun σ τ hστ =>
    hl x x σ τ (fun _ _ => rfl) fun w hw' => hστ w (cone_large (c.room_for_cone hd) hw')
  have ha : flat z = flat a ∨ Trace.window (d*width m) (width m • i) ⊆ box (combine u m) :=
    hz.imp (congrArg flat) lift_window
  change (∫ σ, F x σ ∂c.exterior.updated c.μ.toMeasure t (flat x) (flat z)) =
    ∫ σ, F y σ ∂c.exterior.updated c.μ.toMeasure t (flat y) (flat a)
  rw [c.exterior.integral c.reported,c.exterior.integral c.reported,← he]
  exact c.exterior.cone_eq c.free c.reported _ c.upper (stage_full _ _) (lift_window hw)
    (lift_agreement hx) ha (hf x) (Past.full _ _ _) hs

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
