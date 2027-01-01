module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Expansion

/-! Compare raw source fields at singletons and graph data on
every nonempty support contained in the active region. -/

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


def points (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] (W : Set Site) :
    AddSubgroup (Sheet Site L × Sheet Site L) where
  carrier := {p | ∀ x ∈ W, p.1 x = p.2 x}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro v w h h' x hx
    exact congrArg₂ (· + ·) (h x hx) (h' x hx)
  neg_mem' := by
    intro v h x hx
    exact congrArg Neg.neg (h x hx)

def graph (F : Frame κ) (u r q : ℝ) (W : Set Site) :
    AddSubgroup (Activity F u r × Activity F u r) where
  carrier := {p | ∀ X : Finset Site, X.Nonempty → (∀ x ∈ X, x ∈ W) →
    view F u r (q^2) X p.1 = view F u r (q^2) X p.2}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro v w hv hw X hn he
    change view F u r _ X (v.1+w.1) = view F u r _ X (v.2+w.2)
    rw [map_add,map_add,hv X hn he,hw X hn he]
  neg_mem' := by
    intro v hv X hn he
    change view F u r _ X (-v.1) = view F u r _ X (-v.2)
    rw [map_neg,map_neg,hv X hn he]

theorem small {v w : Activity F u r} (h : (v,w) ∈ graph F u r q W)
    {x : Site} (hx : x ∈ W) : v.1 x = w.1 x := by
  have hh := h {x} (singleton_nonempty x) (by simpa using hx)
  change view F u r (q^2) {x} v = view F u r (q^2) {x} w at hh
  rw [Bundle.view_singleton,Bundle.singleton_apply,Bundle.singleton_apply] at hh
  simpa only [Bundle.home_move,Support.toSlot_single] using congrArg (Bundle.home x) hh

theorem points_mono (h : W ⊆ W') : points L W' ≤ points L W := by
  intro v hz x hx
  exact hz x (h hx)

theorem graph_mono (h : W ⊆ W') : graph F u r q W' ≤ graph F u r q W := by
  intro v hz X hn he
  exact hz X hn (fun x hx => h (he x hx))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
