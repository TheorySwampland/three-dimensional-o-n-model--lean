module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Anchor

/-! Place every registered input in the same local chart using a single translation and one lattice dilation. -/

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
    {a m j k N : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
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

open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (compose)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (act_compose)

namespace Anchor

variable {q : Sphere} {s : Spacing} {w d : ℝ} {o : Site}

structure Room (F : Frame κ) (m j : ℕ) (u r : ℝ) (L : Finset SlotIndex)
    (q : Sphere) (w : ℝ) : Prop where
  small : q.2.val ≤ 1
  lattice : ∃ k : ℤ, q.2.val = F.period^k
  inside : Fits m j u r L q w

variable (hl : Location m j u r L M) (hq : Room F m j u r L q w)

def layout (e : Fin L.card ≃ ↥L) :
    Support.Layout F u w r 1 (fun k => (e k).val.2) {0} where
  center _ := q.1
  scale k := q.2 * (frame m j (e k).val).2
  small k := (mul_le_of_le_one_left (frame m j (e k).val).2.property.le hq.small).trans
    (Native.small m j _)
  period k := by
    obtain ⟨p,hp⟩ := hq.lattice
    obtain ⟨a,ha⟩ := periodic g j (e k).val
    refine ⟨p+a,?_⟩
    change q.2.val * (frame m j (e k).val).2.val = _
    rw [hp,ha,zpow_add₀ F.period_pos.ne']
  inside k x hx := by
    refine ⟨0,mem_singleton_self _,?_⟩
    change ‖(q.2.val * (frame m j (e k).val).2.val) • (r • embed x) + q.1 -
      (1:ℝ) • embed 0‖ + q.2.val * (frame m j (e k).val).2.val * u ≤ w
    rw [map_zero,smul_zero,sub_zero,mul_smul,mul_assoc]
    exact hq.inside _ (e k).property _ hx
  apart k l hn x hx y hy := by
    have he : (e k).val ≠ (e l).val := fun hh => hn (e.injective (Subtype.ext hh))
    have h := hl.apart _ (e k).property _ (e l).property he _ hx _ hy
    have hd := mul_le_mul_of_nonneg_left h q.2.property.le
    rw [mul_add,← norm_smul_of_nonneg q.2.property.le,smul_sub] at hd
    change (q.2.val * (frame m j (e k).val).2.val) * u +
      (q.2.val * (frame m j (e l).val).2.val) * u ≤
      ‖(q.2.val * (frame m j (e k).val).2.val) • (r • embed x) + q.1 -
        ((q.2.val * (frame m j (e l).val).2.val) • (r • embed y) + q.1)‖
    rw [add_sub_add_right_eq_sub,mul_smul,mul_smul,mul_assoc,mul_assoc]
    exact hd

def graph (p : Sample F u r) : Fiber F w 1 {0} :=
  (layout g hl hq L.equivFin.symm).assemble (fun k => p (L.equivFin.symm k).val)

end Anchor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
