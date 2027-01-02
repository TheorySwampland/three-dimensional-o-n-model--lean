module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Menu

/-! Restrict the output support of the real spherical kernel, retaining naturality and the local cost parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

variable (A : Finset I) (K : Kernel I Z M m)

def restricted : Kernel I Z M m := fun a i w => gate A (K a i w)

variable {K}
theorem Natural.restricted (hd : Natural η θ K) :
    Natural η θ (Global.restricted A K) := by
  intro a b ha hab hb i w
  rw [Global.restricted,Global.restricted,← map_smul,← gate_lower,hd a b ha hab hb,map_smul]

namespace Bound
variable (h : Bound η θ h₀ B K)

include h in
theorem restricted (hc : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
    ‖gate A (K a i w)‖ ≤ (A.card + mass w) * B^(i+1)) :
    Bound η θ A.card B (Global.restricted A K) where
  room := h.room
  one := h.one
  test a i f := by
    simp only [Global.restricted,gate,N.eval_push]
    exact h.test _ _ _
  cost := hc

theorem gate_relax (b₀ : ℕ) (g : Bound η θ b₀ B (Global.restricted A K))
    (hn : h₀ ≤ n) (hg : b₀ ≤ n) (k : ℕ) (x : N W) :
    gate A ((h.operation n).relax k x) = (g.operation n).relax k (gate A x) := by
  simp only [operation,max_eq_left hn,max_eq_left hg]
  exact gate_lower A _ _ x

theorem gate_insert (b₀ : ℕ) (g : Bound η θ b₀ B (Global.restricted A K))
    (hs : ∀ a i w, ¬w.1.seen ⊆ A → gate A (K a i w) = 0)
    (hn : h₀ ≤ n) (hg : b₀ ≤ n) (hk : k < n) (i : ℕ) (x : N W) :
    gate A ((h.operation n).insert k i x) = (g.operation n).insert k i (gate A x) := by
  have hh : k < max n h₀ := hk.trans_le (le_max_left ..)
  have hl : k < max n b₀ := hk.trans_le (le_max_left ..)
  apply N.ext
  intro f
  let L := fun y => N.eval _ (gate A ((h.operation n).insert k i y)) f
  let R := fun y => N.eval _ ((g.operation n).insert k i (gate A y)) f
  have hL : Letter.Period.Magnetic.Initial.Tested L := by
    simp only [L,operation,dite_eq_left hh,gate,N.eval_push,Channel.push_eval]
    exact ⟨_,fun _ => rfl⟩
  have hR : Letter.Period.Magnetic.Initial.Tested R := by
    simp only [R,operation,dite_eq_left hl,gate,N.eval_push,Channel.push_eval]
    exact ⟨_,fun _ => rfl⟩
  have he (r : ℕ) : h.level n r = g.level n r := by
    simp only [level,max_eq_left hn,max_eq_left hg]
  refine congrFun (tested_atom (a := h.level n k) hL hR fun w => ?_) x
  unfold L R
  have hw : gate A (atom (h.level n k) w) =
      if w.1.seen ⊆ A then atom (g.level n k) w else 0 := by
    rw [he,atom,map_smul,gate_dirac]
    split
    · rfl
    rw [smul_zero]
  rw [hw,h.insert_atom hk,map_smul,he]
  split
  · rw [g.insert_atom hk]
    rfl
  next ho => rw [hs _ _ _ ho,smul_zero,map_zero,map_zero,map_zero]

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
