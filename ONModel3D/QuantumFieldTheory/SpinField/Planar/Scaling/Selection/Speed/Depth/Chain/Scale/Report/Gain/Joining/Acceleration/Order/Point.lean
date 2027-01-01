module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Adjoin

/-! The sector enlargement leaves each inverse and source
map local. Only the backward operation reads a parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

open Network Network.Flow
open Acceleration.Bundle (Activity Sheet view)
open Support (Space)
open Register (Packet output)
open scoped Classical

variable {κ L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : Frame κ} {u r H δ q ε : ℝ} {η : Wide}
    {m a N i j d : ℕ} {W W' : Set Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

open Acceleration.Bundle (repeatAlong)
open Network.Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root
local notation "A" => Activity F u r
local notation "M" => Sheet Site (Mass F u)
local notation "U" => Sheet Site L


structure Located (m : ℕ) (q : ℝ) (d : Data (Activity F u r) (Sheet Site L)) : Prop where
  read : ∀ j W, Range.Maps (d.Q j) (graph F u r q W) (points L W)
  insert : ∀ j W, Range.Maps (d.S j) (points L W) (graph F u r q W)
  menu : ∀ W, Range.Maps d.J (points L W) (graph F u r q W)
  back : ∀ j W W', (∀ x ∈ W, Block.index 0 m x ∈ W') →
    Range.Maps (d.R j) (points L W') (points L W)

theorem inject (c : L →L[ℝ] Mass F u) {v w : U} (h : (v,w) ∈ points L W) :
    ((repeatAlong id c v,0),(repeatAlong id c w,0)) ∈ graph F u r q W := by
  intro X hn he
  change view F u r (q^2) X (repeatAlong id c v,0) =
    view F u r (q^2) X (repeatAlong id c w,0)
  by_cases hx : X.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hx
    have hv : v x = w x := h x (he x (mem_singleton_self x))
    rw [Bundle.view_singleton,Bundle.singleton_apply,Bundle.singleton_apply]
    exact congrArg _ (congrArg _ (congrArg c hv))
  have hX := card_pos.mpr hn
  rw [view,dite_eq_left (show 2 ≤ X.card from by omega),Bundle.higher_apply,Bundle.higher_apply]

theorem locate {d₀ : Data M U} (h : Bundle.OnSites m d₀)
    (T : ℕ → Bundle.Sector F u r →L[ℝ] A) (q : ℝ) : Located m q (d₀.adjoin T) := by
  constructor
  · intro j W v hv x hx
    obtain ⟨c,hc⟩ := h.project j
    change d₀.Q j v.1.1 x = d₀.Q j v.2.1 x
    rw [hc]
    exact congrArg c (small (v := v.1) (w := v.2) hv hx)
  · intro j W v hv
    obtain ⟨c,hc⟩ := h.insert j
    change ((d₀.S j v.1,0),(d₀.S j v.2,0)) ∈ _
    rw [hc]
    exact inject c hv
  · intro W v hv
    obtain ⟨c,hc⟩ := h.menu
    change ((d₀.J v.1,0),(d₀.J v.2,0)) ∈ _
    rw [hc]
    exact inject c hv
  intro j W W' he v hv x hx
  obtain ⟨c,hc⟩ := h.back j
  change d₀.R j v.1 x = d₀.R j v.2 x
  rw [hc]
  exact congrArg c (hv _ (he x hx))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
