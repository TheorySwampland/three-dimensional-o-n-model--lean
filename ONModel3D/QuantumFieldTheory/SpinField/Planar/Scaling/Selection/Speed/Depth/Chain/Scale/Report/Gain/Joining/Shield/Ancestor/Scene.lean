module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Horizon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a physical scene the width and the price per ledger cell are
both fixed before choosing a new restart depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Ancestor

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


theorem path (hr : Cut.Request M₀ a c ε I γ) :
    ∃ b ≤ N-k, Packed F₀ v s₀ I b (Scene.dueAt n R m₀) := by
  refine horizon (F := F₀) (C := Shield.Lattice.Mesh.capacity R (ranks n R) (2*m₀))
    (pivot := N-k) (last := N+1-d) hr (zero_le_one.trans C.big)
    (g.positive_level C mask) ?_
  intro i
  exact cap_home (R := R) (ℓ := ℓ) i.property.1

include g in
theorem raised (d : ℕ) :
    Raised (directory L ℓ N g.positive) G₀ (g.dossier d mask) ℓ N := by
  intro i l hi hl
  obtain ⟨u,hu,h⟩ := g.raised i l hi hl
  change L.level u = l at hu
  refine ⟨u,congrArg (size m ℓ N) hu,?_⟩
  change dist _ _ ≤ size m ℓ N (L.level u)
  rw [hu]
  exact h

def factor (n m R m₀ d : ℕ) :=
  slots m d R + 4*Scene.dueAt n R m₀ * volume R

theorem ancestor_count {M : Layout (Query L n ℓ N v R o)} (hp : Packed F₀ v s₀ I b (Scene.dueAt n R m₀))
    {hr : r₀ ≤ R} {r : Room (g.dossier d mask) G₀ (g.mapAt mask hr) M}
    {E : Epoch L (g.dossier d mask) M N k d}
    {ha : (I : Set (Query L n ℓ N v R o)).Pairwise (M).apart}
    (hc : Covers D V r E ha ℓ b) : V.card ≤ factor n m R m₀ d * I.card := by
  have hh : size m ℓ N (min N (N+1-b)) ≤ (F₀).height b :=
    le_mul_of_one_le_left (size_pos ..).le
      (show 1 ≤ 2*(R:ℝ) by linarith only [show 1 ≤ (R:ℝ) from Nat.one_le_cast.mpr g.large])
  have hs (i) : 1/s₀ * (G₀).balls.radius i ≤ (G₀).side i := by
    rw [one_div,inv_mul_le_iff₀ (zero_lt_one.trans_le C.big)]
    exact (le_mul_of_one_le_right ((G₀).balls.positive i).le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 256))).trans ((G₀).span_le m₀ i)
  have hd := charged (F := F₀) hc g.positive (fun _ => rfl) hh hs (raised g mask d)
  refine (charge hd).trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.2.1) _).trans_eq ?_)
  unfold factor
  ring

end Physical.Ancestor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
