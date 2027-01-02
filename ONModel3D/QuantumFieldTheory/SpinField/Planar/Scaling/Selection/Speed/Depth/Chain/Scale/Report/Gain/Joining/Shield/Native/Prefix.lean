module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Prefix

/-! Every finite prefix can be put on a common physical chart. Only existence is used here, so the scale may depend on the entire prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet fine width_real)
open Acceleration.Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Fair (SlotIndex append)
open Direct (Route Delivered parent)
open Translation.Packet (outside packets mem_packets)
open Precision.Circuit.Prune.Display (step)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m j k N₀ : ℕ} {L : Finset SlotIndex}
    {M₀ M B Z : Finset Site} {U : ℕ → Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid act)
open Translation.Reversal.Direct
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Function (update update_self update_of_ne)
open Turn.Draw (Choice assemble)
open Slot (Mass)
open Filter
open scoped Topology

variable {η : Wide} {v : Stack.Tape} {V : Flow.Family → ℝ}
    {S D : Finset (Finset Site)} {n : ℕ}
    {P : Slot.Mass F u →L[ℝ] Slot.Mass F u}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace Collection

open Critical (Spacing)

theorem small_enough (F : Frame κ) {w : ℝ} (hw : 0 < w) (m j : ℕ) (u r : ℝ)
    (L : Finset SlotIndex) :
    ∀ᶠ k : ℕ in atTop, Anchor.Fits m j u r L (0,Slot.scale F k) w := by
  have hF : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr F.ratio.property).le
    (inv_lt_one_of_one_lt₀ hF)
  refine (eventually_all_finset L).mpr fun i _ => ?_
  refine (eventually_all_finset i.2).mpr fun z _ => ?_
  have hh := ht.mul_const (‖center m j r i z‖ + sizeAt m j u i)
  rw [zero_mul] at hh
  filter_upwards [hh.eventually_le_const hw] with k hk
  rw [add_zero,norm_smul_of_nonneg (Slot.scale F k).property.le,← mul_add,
    Slot.scale_val,← inv_pow]
  exact hk

include g in
theorem finite_prefix {w : ℝ} (hw : 0 < w) (h : Shield.Final.Direct.Prefix m H U N₀ M₀ L) :
    start M₀ ∉ L ∧
      ∃ (j : ℕ) (M : Finset Site) (q : Sphere), j ≤ N₀ ∧
        Location m j u r (slots M₀ L) M ∧
        Anchor.Room F m j u r (slots M₀ L) q w := by
  refine ⟨fun hi => (Nat.lt_irrefl 0) (h.complete _ hi).1,?_⟩
  obtain ⟨j,hj,h⟩ := h
  obtain ⟨M,hl⟩ := delivered g h
  obtain ⟨k,hk⟩ := (small_enough F hw m j u r (slots M₀ L)).exists
  exact ⟨j,M,(0,Slot.scale F k),hj,hl,Slot.scale_le_one F k,⟨_,Slot.scale_lattice F k⟩,hk⟩

end Collection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
