module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the three graphs in a single common area budget, leaving the middle graph untouched during both selections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch
open QFTInfra.Foundation (Point)
open Folded (Selected basic premium)
open Lens (View Away wider pole_norm basic_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U R K s T : ℝ} {g h J : Graph}
    {v : View F c r} {M m : Model F} {x y : Network.Flow.Family}

set_option maxHeartbeats 1000000 in
theorem selected (f : Graph → ℝ)
    (hf : Fit F) (hm : 2*m.guard ≤ U) (hK : 0 < K)
    (hs : 0 ≤ s) (hr : s ≤ 1/8) (hs' : m.radius*s = 1) (ht : 0 ≤ T)
    (he : ∀ a : Graph, m.Valid a.point s Finset.univ a → |f a| ≤ T*m.price s a)
    (hg : Away v M U R g) (hh : Away v M U R h) (hj : Folded.Full m J)
    (hs₁ : Loose v m.guard U true J g) (hs₂ : Loose v m.guard U false J h)
    (hx : Selected (wider F U) g v.axis K x) (hy : Selected (wider F U) h v.axis K y) :
    |f (union J (union (v.placed true x) (v.placed false y)))| ≤
      basic m y * (basic m x * ((T * m.price s J) *
        (premium m (Folded.side K R s v.pose g) * premium m (Folded.side K R s v.pose h)))) := by
  have h₁ := (v.visible hf hm hg.safe hg.remote hx true).full
  have h₂ := (v.visible hf hm hh.safe hh.remote hy false).full
  have ha := v.separated hm hg.safe hh.safe hg.remote hh.remote hx hy
  have hu : 0 < U := by linarith only [hm,m.guard_pos]
  have hp : m.guard ≤ U := by linarith only [hm,m.guard_pos]
  have h₃ := both (hs₁.separated hx hp) (hs₂.separated hy hp)
  refine (hj.bound (h₁.union h₂ ha) h₃ hs' ht he).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((union_cost m s _ _).trans (mul_le_mul (hg.pays m true hu hK hx hs hr)
      (hh.pays m false hu hK hy hs hr) (m.price_pos _ _).le
        (mul_nonneg (basic_pos m x).le (Real.exp_pos _).le))) (m.price_pos _ _).le) ht).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
