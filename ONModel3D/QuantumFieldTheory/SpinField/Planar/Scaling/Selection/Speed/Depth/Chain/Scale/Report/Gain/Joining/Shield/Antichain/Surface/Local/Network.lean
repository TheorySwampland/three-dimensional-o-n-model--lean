module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Local.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Local.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Network
import Mathlib.Tactic.Linarith

/-! Connect a genuine arrival to the distant old support. Its selected roots alone pay the observation radius, and its other cells pay only a local fee. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Finset
open Shield.Lattice (size size_pos size_later size_self axis axis_dist axis_mul point)
open Stress.Fixed.Construction.Mesh.Root.Block (width index center)
open Acceleration.Register (Geometry width_real)
open scoped Classical
set_option maxHeartbeats 900000

namespace Window

variable {m j : ℕ} {r H u δ d : ℝ} {L : Experiment.Layout m} {A : Finset L.Index}
    {X Y V : Finset Site} {x y : Site}
    (w : Window m)
local notation "W" => (width m:ℝ)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (Growth tax grow)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
variable {a b c : Cloud} {A₀ K : ℝ}
variable {R : ℝ}

variable {w}
open Acceleration.Register (Packet size)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop
open Turn.Draw (Marked output attached)
open Seed.Cap.Occupied.History.Cloud (tax_nonneg)
variable {M : Finset Site} {S E : Finset (Finset Site)} {p : Marked}

theorem Remote.network (h : w.Remote a j R M)
    (g : Geometry m H r u δ) (hp : p ∈ attached m H S M) (hD : Packet H p.1)
    (hK : 1 ≤ K) (hh : 32*H + 32 ≤ K) (hR : 32 ≤ R) :
    ∃ b, Growth a b (p.1.card * tax R + size p.1 * tax K) ∧
      w.Remote b j R (M ∪ output m p.2) ∧ w.Guard b j (output m p.2) := by
  have hr : 1 ≤ R := by linarith only [hR]
  obtain ⟨T,hT,hc,hl⟩ := Join.linked_roots g hp hD
  obtain ⟨b,hb,ht⟩ := h.mark hT hr
  obtain ⟨c,hg,hc'⟩ := ht.guard.network hl hK hh
  have h₀ : w.Guard c j (output m p.2) := fun x hx => hc' x (mem_union_right _ hx)
  refine ⟨c,(hb.trans hg).raise ?_,(h.preserve (hb.trans hg)).union (h₀.remote hR),h₀⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (tax_nonneg hr))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Join.output_bound g hD)) (tax_nonneg hK))

open Network.Flow (Frame)
open Precision.Circuit (places)
open Precision.Circuit.Rebase (Inside)
variable {κ : Type} {F : Frame κ} {l : ℕ}

theorem Remote.occupied (h : w.Remote a (j+1) R M)
    (g : Acceleration.Cluster.Scheme F u r H δ m l)
    (hp : p ∈ attached m H S M) (hD : Packet H p.1) (hE : E ⊆ p.1)
    (hK : 1 ≤ K) (hh : 32*H + 32 ≤ K) (hw : 64*W ≤ K) (hR : 32 ≤ R) :
    ∃ b, Growth a b (p.1.card * tax R + 2 * (size p.1:ℝ) * tax K) ∧
      w.Remote b (j+1) R (M ∪ output m p.2) ∧ w.Marks b j (Acceleration.Register.support E) := by
  obtain ⟨b,hb,hb',hv⟩ := h.network g.geometry hp hD hK hh hR
  have he : Inside m r δ (Acceleration.Register.support E) (output m p.2) := by
    intro x hx
    obtain ⟨y,hy,ht⟩ := places g hD hE p.2 _ hx
    exact ⟨y,hy,(add_le_add le_rfl (mul_le_mul_of_nonneg_left g.room
      (inv_pos.mpr (width_real m)).le)).trans ht⟩
  obtain ⟨c,hc,hc'⟩ := hv.fill g.geometry he hK hw
  refine ⟨c,(hb.trans hc).raise ?_,hb'.preserve hc,hc'⟩
  have hs : (Acceleration.Register.support E).card ≤ size p.1 := by
    rw [(hD.mono hE).support_card]
    exact sum_le_sum_of_subset hE
  rw [add_assoc,two_mul,add_mul]
  exact add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (tax_nonneg hK)))

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
