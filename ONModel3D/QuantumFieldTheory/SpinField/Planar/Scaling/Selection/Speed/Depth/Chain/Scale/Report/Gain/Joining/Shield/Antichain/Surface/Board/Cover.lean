module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Top
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Seed

/-! Extend an existing receipt by one final packet without altering its original site scales. Every previously measured position remains in the same charged family. -/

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
open Precision.Circuit.Rebase (Inside)
variable {w}

variable {R : ℕ}

theorem complete (h : w.Guard a j V) (hv : V.Nonempty) (hV : V ⊆ box R)
    (hK : 1 ≤ K) (hk : 64*R+32 ≤ K)
    (hg : Growth (w.initial A) a (d * tax K)) :
    ∃ b, Growth (w.initial A) b ((d+(box R).card) * tax K) ∧
      w.Marks b j (box R) ∧ (∀ i, b.Contains (a.point i) (a.height i)) := by
  obtain ⟨b,hb,hh⟩ := h.top hv hV (Subset.refl _) hK hk
  exact ⟨b,by rw [add_mul]; exact hg.trans hb,hh,hb.kept⟩

theorem Marks.retain (h : w.Marks a j X)
    (he : ∀ i, b.Contains (a.point i) (a.height i)) : w.Marks b j X := by
  intro x hx
  obtain ⟨i,hi,hs⟩ := h _ hx
  obtain ⟨k,hk,hk'⟩ := he i
  exact ⟨k,hk.trans hi,hk'.trans hs⟩

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
