module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Level

/-! Center the entire record at one chosen fine site. Only the last occupied level enters this placement. -/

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

def focus (m j : ℕ) (r : ℝ) (s : Spacing) (o : Site) : Sphere :=
  (-(s.val • ((step m j).val • (r • embed o))),s)

def Fits (m j : ℕ) (u r : ℝ) (L : Finset SlotIndex) (q : Sphere) (w : ℝ) : Prop :=
  ∀ i ∈ L, ∀ z ∈ i.2, ‖q.2.val • center m j r i z + q.1‖ + q.2.val * sizeAt m j u i ≤ w

theorem split_scale (hi : i.1 ≤ j+1) :
    (step m j).val = (frame m j i).2.val * (step m (i.1-1)).val := by
  change ((width m:ℝ)⁻¹)^j =
    ((width m:ℝ)⁻¹)^(j-(i.1-1)) * ((width m:ℝ)⁻¹)^(i.1-1)
  rw [← pow_add,Nat.sub_add_cancel (show i.1-1 ≤ j by omega)]

theorem displacement (hi : i.1 ≤ j+1) (z o : Site) :
    center m j r i z - (step m j).val • (r • embed o) =
      (frame m j i).2.val • (r • (embed z - (step m (i.1-1)).val • embed o)) := by
  rw [center,smul_sub,smul_sub,smul_comm r (step m (i.1-1)).val,
    split_scale hi,mul_smul]

theorem fit (hr : 0 < r) (hu : 0 ≤ u) (hd : 0 ≤ d) (hl : ∀ i ∈ L, i.1 ≤ j+1)
    (he : ∀ i ∈ L, ∀ z ∈ i.2, ‖embed z - (step m (i.1-1)).val • embed o‖ ≤ d)
    (hs : s.val * (r*d+u) ≤ w) :
    Fits m j u r L (focus m j r s o) w := by
  intro i hi z hz
  change ‖s.val • center m j r i z + -(s.val • ((step m j).val • (r • embed o)))‖ +
    s.val * sizeAt m j u i ≤ w
  rw [← sub_eq_add_neg,← smul_sub,norm_smul_of_nonneg s.property.le,
    displacement (hl i hi),norm_smul_of_nonneg (frame m j i).2.property.le,
    norm_smul_of_nonneg hr.le,sizeAt,← mul_add,← mul_add]
  have hb := add_le_add_left (mul_le_mul_of_nonneg_left (he i hi z hz) hr.le) u
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hb (frame m j i).2.property.le).trans
      (mul_le_of_le_one_left (add_nonneg (mul_nonneg hr.le hd) hu) (small m j i)))
    s.property.le).trans hs

end Anchor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
