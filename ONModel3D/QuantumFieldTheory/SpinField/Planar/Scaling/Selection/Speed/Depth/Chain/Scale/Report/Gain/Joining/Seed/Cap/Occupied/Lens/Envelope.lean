module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Bill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the physical joint reading on every pair of selected
families. Their size and mark factors are kept separate for the
two successive selections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration
open QFTInfra.Foundation (Point)
open Folded (Selected basic premium face)

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U R K s T : ℝ} {g h : Graph}
    {v : View F c r} {M m : Spherical.Projection.Registration.Model F}
    {x y : Network.Flow.Family}

local notation "F₁" => wider F U

theorem basic_pos (m : Spherical.Projection.Registration.Model F) (x : Network.Flow.Family) :
    0 < basic m x := by
  have h₁ := m.cost_pos
  have h₂ := m.mark_pos
  unfold basic Mixed.Terminal.fee
  positivity

theorem Away.pays (hg : Away v M U R g) (m : Spherical.Projection.Registration.Model F)
    (b : Bool) (hU : 0 < U) (hK : 0 < K)
    (hx : Selected (F₁) g v.axis K x) (hs : 0 ≤ s) (hr : s ≤ 1/8) :
    m.price s (face (pole_norm b) v.pose x) ≤
      basic m x * premium m (Folded.side K R s v.pose g) := by
  refine Folded.side_price m (pole_norm b) hx hK v.norm_axis hg.safe hg.pos hg.bound
    (fun i => ?_) hs hr
  change QFTInfra.Foundation.radius (v.moved (x.2 i).center) ≤ 2
  linarith only [v.position hU hg.safe hg.remote hx i,margin_pos F]

theorem selected_bound (f : Graph → ℝ)
    (hf : Fit F) (hm : 2*m.guard ≤ U) (hK : 0 < K)
    (hs : 0 ≤ s) (hr : s ≤ 1/8) (hs' : m.radius*s = 1) (ht : 0 ≤ T)
    (he : ∀ a : Graph, m.Valid a.point s Finset.univ a → |f a| ≤ T*m.price s a)
    (hg : Away v M U R g) (hh : Away v M U R h)
    (hx : Selected (F₁) g v.axis K x) (hy : Selected (F₁) h v.axis K y) :
    |f (Patch.union (v.placed true x) (v.placed false y))| ≤
      basic m y * (basic m x * (T * (premium m (Folded.side K R s v.pose g) *
        premium m (Folded.side K R s v.pose h)))) := by
  have h₁ := (v.visible hf hm hg.safe hg.remote hx true).full
  have h₂ := (v.visible hf hm hh.safe hh.remote hy false).full
  have ha := v.separated hm hg.safe hh.safe hg.remote hh.remote hx hy
  have hu : 0 < U := by linarith only [hm,m.guard_pos]
  refine (h₁.bound h₂ ha hs' ht he).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hg.pays m true hu hK hx hs hr)
    (hh.pays m false hu hK hy hs hr) (m.price_pos _ _).le
    (mul_nonneg (basic_pos m x).le (Real.exp_pos _).le)) ht).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
