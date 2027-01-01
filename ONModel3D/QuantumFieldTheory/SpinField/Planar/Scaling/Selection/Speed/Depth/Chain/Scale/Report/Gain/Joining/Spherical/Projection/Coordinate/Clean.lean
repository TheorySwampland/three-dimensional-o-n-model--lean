module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! All words of a finite local graph are clean in the open
unit ball. This includes configurations with a leg at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (Local Line point)
open Calibration.High
open scoped Ring

namespace Coordinate

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

open QFTInfra.Foundation (radius)
open Network.Mobius (Ball)
open Network.Mobius.Table (Clean Converges Kit tree_converges kids_apart
  tree extent kids kids_eq clean_mono symmetric)
open Equator.Rigid (normalizedKernel)
open Diagram (Branch first last center size)
open Diagram.Weight (validClosure)

theorem extent_le {s : Diagram.Shape} (y : Diagram.Data s) (i : Branch s) :
    extent B y i ≤ (Mark.Tree.item y i).last B := by
  have hh : size B y (last i) = (Mark.Tree.item y i).last B := by cases i <;> rfl
  have hp := Item.last_pos X.F.ratio_ge (Mark.Tree.item y i)
  cases i with
  | inl i => exact hh.le
  | inr i =>
    rw [extent,hh]
    exact mul_le_of_le_one_right hp.le (by norm_num [Network.Mobius.Table.unit])

theorem room (w : Local X.F u) (i : Branch (form (kinds w.val))) :
    Ball (center (Mark.Tree.data w.val) (first i)) (extent B (Mark.Tree.data w.val) i) ⊆
      Ball 0 1 := by
  intro x hx
  let t := Mark.Tree.item (Mark.Tree.data w.val) i
  have hh : ‖t.center‖ + X.F.protect * t.last B < u := by
    unfold t
    rw [Mark.Tree.item_draw]
    exact w.property.2.2 _
  have hp := t.last_pos X.F.ratio_ge
  have he := mul_le_mul_of_nonneg_right X.h.fit.one hp.le
  have hv : radius (x-t.center) < t.last B := by
    unfold t
    rw [Mark.Tree.item_center]
    exact lt_of_lt_of_le hx (extent_le X _ _)
  change radius (x-0) < 1
  rw [sub_zero]
  have hr := Network.Mobius.radius_sub_le x t.center 0
  rw [sub_zero,sub_zero] at hr
  refine hr.trans_lt ((add_lt_add_of_lt_of_le hv (Collision.Ring.radius_le_two_norm t.center)).trans ?_)
  have hu : ‖t.center‖ + X.F.protect * t.last B < 1/2 := hh.trans X.h.upper
  linarith only [hu,hp,he]

theorem clean (w : Local X.F u) :
    Acceleration.Graph.table (normalizedKernel Q) Δ X.k X.F w.val ∈ Clean (Ball 0 1) := by
  let d₀ := Mark.Tree.data w.val
  have ha := X.h.fit.protect
  have hb := X.h.fit.ratio
  have hv : Diagram.Valid X.F.protect B d₀ :=
    valid_draw X.h.fit.one X.F.ratio_ge hb (P := kinds w.val) (fun _ => rfl) w.property.1
  have hx : d₀ ∈ validClosure X.F.protect B (form (kinds w.val)) := subset_closure hv
  let l := (⊤ : Filter Unit)
  have hk : Kit.Converges l (fun _ => X.k) X.k :=
    ⟨fun _ _ => tendsto_const_nhds,fun _ => rfl,fun _ => rfl,X.valid.small,X.valid.linear.outside⟩
  have hs := symmetric X.valid.geometry.conformal
  have hK : Network.Mobius.Table.Kernels l (fun _ => normalizedKernel Q) (normalizedKernel Q) :=
    fun n i y y₀ hy ht => (X.valid.geometry.continuous n i y₀ hy).tendsto.comp ht
  have ht := Converges.prod (kids B d₀ none)
    (fun j _ => tree_converges ha hb hx (tendsto_const_nhds (x := d₀)) (fun _ _ => rfl)
      (fun _ _ => rfl) (tendsto_const_nhds (x := Δ)) hk hK (fun _ => hs) hs
      (Fintype.card (Branch (form (kinds w.val)))) j)
    fun _ hi _ hj hij => kids_apart ha hb hx hi hj hij
  have hh := ht.clean
  rw [kids_eq (one_lt_two.trans_le (Mark.Book.bound X.h.fit)) hb hv] at hh
  refine clean_mono ?_ hh
  exact Set.iUnion₂_subset fun i _ => room X w i

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
