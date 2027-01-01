module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Trail

/-! All chart requests carry a common horizon. At base zero they also retain
the original path at constant density after thinning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical

open Frontier.Letter.Physical
open Frontier.Letter.Physical.Ancestor

open Shield.Lattice (Space Archive Folder size size_pos size_strict size_later directory point
  Scene Query Choice folder ranks span capAt cap_home epoch)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer (Room Spot ScaleMap Issue)
open Layer.Issue (source)

variable {Y : Type} [DecidableEq Y] {m ℓ n d N k b r₀ R v m₀ a : ℕ}
    {α δ β c ε γ : ℝ} {o : Space}
    {L : Experiment.Layout m} {σ : Layer.Sensor L}
    (g : Scene L ℓ N v R o σ) (C : Choice R (ranks n R) m₀ α δ β)
    (mask : Issue L n → Prop) {I : Finset (Query L n ℓ N v R o)}
    {D : Archive Y} {V : Finset Y}

local notation "F₀" => folder C (Scene.positive g) (Scene.raised g) mask
local notation "M₀" => Scene.planAt g C mask k d
local notation "G₀" => Scene.mesh g mask
local notation "s₀" => span R (ranks n R) m₀



abbrev ledger (g : Scene L ℓ N v R o σ) (C : Choice R (ranks n R) m₀ α δ β)
    (mask : Issue L n → Prop) (k d : ℕ) :=
  onPath (g.mesh mask) (g.planAt C mask k d) (span R (ranks n R) m₀)

theorem ledger_order (k d : ℕ) :
    g.Order mask (ledger g C mask k d) := ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

def Near {T : Type} {R : ℝ} {K : ℕ} (G : Shield.Lattice.Mesh T R K) (s : ℝ) (I : Finset T) :=
  ∃ h : ℕ, h+1 ≤ 2*I.card ∧ ∃ f : ℕ → Space,
    (∀ j < h, dist (f j) (f (j+1)) ≤ 14*s) ∧
    ∀ i ∈ I, ∃ j ≤ h, dist (f j) (G.center i) + G.width i ≤ 6*s

theorem packed (hr : Cut.Request (ledger g C mask k d) a c ε I γ) :
    ∃ b ≤ N-k, Packed F₀ v s₀ I b (Scene.dueAt n R m₀) ∧ (b = 0 → Near G₀ s₀ I) := by
  let c₀ := Shield.Lattice.Mesh.capacity R (ranks n R) (2*m₀)
  cases hr with
  | batch h hi _ hm _ _ =>
    obtain ⟨hb,hc⟩ := trail_batch h
    refine ⟨_,h.above,packed_batch (F := F₀) (C := c₀) (pivot := N-k) (last := N+1-d)
      hb hi hm (zero_le_one.trans C.big),?_⟩
    intro he
    obtain ⟨h,hh,f,hf,hj⟩ := hc he
    exact ⟨h,hh.trans hm,f,hf,fun i h' => hj i (hi h')⟩
  | @single i hi _ =>
    refine ⟨_,hi.le,packed_single (F := F₀) (C := c₀) (pivot := N-k) (last := N+1-d)
      (g.positive_level C mask i) ?_,fun he => ((g.positive_level C mask i).ne' he).elim⟩
    exact cap_home (R := R) (ℓ := ℓ) i.property.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
