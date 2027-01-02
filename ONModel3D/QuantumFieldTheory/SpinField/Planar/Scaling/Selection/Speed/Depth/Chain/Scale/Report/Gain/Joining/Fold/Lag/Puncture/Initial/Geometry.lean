module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Fixed.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Two disjoint inner reports for a separated insertion fit inside the common annulus. The displaced scalar reference cube is also contained in the larger free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Relay.Layout (Placed domain)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Classical

variable {m N J d b L n₀ : ℕ} {z v : Site}

structure Separation (m N J d b : ℕ) (z v : Site) : Prop where
  home : Placed m N J d z
  side : Placed m N J d (z+v)
  disjoint : Disjoint (TreeJet.Layout.outer m (J^N) d z : Set Site)
    (TreeJet.Layout.outer m (J^N) d (z+v) : Set Site)
  inner : (TreeJet.Layout.outer m (J^N) d z : Set Site) ∪
    (TreeJet.Layout.outer m (J^N) d (z+v) : Set Site) ⊆ TreeJet.Layout.inner m (J^N) b z
  free : ∀ L, StatisticalMechanics.move (center 0 L (z+v)-center 0 L z) (box (4*(width L*d))) ⊆
    box (4*(width L*b))

set_option maxHeartbeats 1200000 in
theorem separation (h : Placed m N J b z)
    (hd : width m * (32*Survey.thickness 4 (J^N)) ≤ d)
    (hs : 4*(d:ℝ) ≤ ‖v‖) (hl : 64*‖v‖ ≤ b) : Separation m N J d b z v := by
  have ha : d ≤ b := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hs,hl,Nat.cast_nonneg (α := ℝ) d])
  have hu := reduced h ha hd
  have hv : Placed m N J d (z+v) := by
    refine ⟨h.exponent,h.large,hu.room,?_⟩
    linarith only [norm_add_le z v,hs,hl,h.bound,Nat.cast_nonneg (α := ℝ) d]
  have he : ‖z+v-z‖ = ‖v‖ := by rw [add_sub_cancel_left]
  refine ⟨hu,hv,Set.disjoint_left.mpr ?_,Set.union_subset_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro x hx hy
    have hx' := hu.room.limit hx
    have hy' := hv.room.limit hy
    have ht := norm_sub_le_norm_sub_add_norm_sub (z+v) x z
    rw [he,norm_sub_rev (z+v) x] at ht
    have h₀ : (64:ℝ) ≤ d := by exact_mod_cast hu.room.minimum
    linarith only [hx',hy',ht,h₀,hs]
  · intro x hx
    exact h.room.within ((hu.room.limit hx).trans
      (by linarith only [hs,hl,Nat.cast_nonneg (α := ℝ) d]))
  · intro x hx
    refine h.room.within ((norm_sub_le_norm_sub_add_norm_sub x (z+v) z).trans ?_)
    rw [he]
    linarith only [hv.room.limit hx,hs,hl,norm_nonneg v]
  intro L x hx
  have hx' := (Block.mem_move_box _ _ _).mp hx
  let w := center 0 L (z+v)-center 0 L z
  have hw : ‖w‖ = (width L:ℝ)*‖v‖ := by
    unfold w
    rw [← dist_eq_norm,Block.center_dist,he]
  have hh : ‖x‖ ≤ ‖x-w‖ + ‖w‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-w) w
  rw [mem_box_norm]
  refine hh.trans ((add_le_add hx' hw.le).trans ?_)
  push_cast
  rw [mul_left_comm (4:ℝ),mul_left_comm (4:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs,hl,norm_nonneg v]) (Nat.cast_nonneg _)

namespace Separation

variable {A : Type} [Fintype A] [Nonempty A] {K : Channel (width m) A}
    {Q : Model (↥(domain m J) → A)} {k B : ℕ} {r δ η τ : ℝ}
    (e : Separation m N J d b z v) (h : Placed m N J b z) (hc : Meet.Mixing.Interior K)

theorem passage (hB : TreeJet.Layout.budget m N ≤ B)
    (hq : Transferable K B J k r δ η Q) :
    Passage Q k r δ η ↑(TreeJet.Layout.outer m (J^N) b z) (h.sample hc)
      ((e.home.sample hc).join (e.side.sample hc)) := by
  refine h.passage hc hB hq (((e.home.sensor hc).bundle.join
    (e.side.sensor hc).bundle e.disjoint).mono e.inner ?_)
  have hj : 2 ≤ J := by have := h.large; have := Block.width_pos m; omega
  rw [← two_mul]
  exact Nat.mul_le_mul_right _ hj

variable [MeasurableSpace A] [MeasurableSingletonClass A] {P : Sensor A 0 L} {ν : State}

theorem residual (hq : Measured P ν Q) (hr : Repeated L P.read)
    (hp : Relay.Restore.Passive hc P J τ)
    (ht : Relay.Relative.Resolution ν J N n₀ τ) (hn : n₀ ≤ width L) :
    Residual Q (h.sample hc) (e.side.sample hc) P (center 0 L z) (width L*b)
      (Real.exp (-((J:ℝ)^2))) := by
  have hw : n₀ ≤ width L*b :=
    hn.trans (Nat.le_mul_of_pos_right _ (by have := h.room.minimum; omega))
  exact ht hc P Q hr hq hp h (by omega) hw
    ((e.side.sensor hc).uses.mono (Set.Subset.trans Set.subset_union_right e.inner))

end Separation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
