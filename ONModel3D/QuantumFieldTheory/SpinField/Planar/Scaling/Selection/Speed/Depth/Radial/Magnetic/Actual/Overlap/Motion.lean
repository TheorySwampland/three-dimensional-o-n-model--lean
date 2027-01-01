module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Linear
import Mathlib.Tactic.Abel

/-! Translation statements add for summable source layers. Scalar
centering does not change the price on the primitives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Transport (summed_hasSum)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zeroMean_sum)
open scoped Topology

structure Motion (hh : Homogeneous q) (k : ℕ) (b B : ℝ) (V H : Layers A) : Prop where
  left : HasSum (fun r => (Hilbert.tests q).expand (box r) (V r)) (summed q V)
  right : HasSum (fun r => (Hilbert.tests q).expand (box r) (H r)) (summed q H)
  shift : Shifts hh k b B (summed q V - summed q H)

variable {T W : Layers A} {B R c : ℝ}

theorem Motion.zero (hh : Homogeneous q) (hk : 1 ≤ k) (b : ℝ) (hB : 0 ≤ B) :
    Motion hh k b B 0 0 := by
  have he : summed q 0 = 0 := by simpa only [zero_smul] using (summed_scale (p := q) 0 0)
  have hz : HasSum (fun r => (Hilbert.tests q).expand (box r) ((0 : Layers A) r)) (summed q 0) := by
    simp only [he,Pi.zero_apply,← Meet.Correction.expand_apply,map_zero]
    exact hasSum_zero
  refine ⟨hz,hz,?_⟩
  have h := Tier.constant_shifts (d := b) hh hk 0
  rw [zero_smul] at h
  rw [sub_self]
  exact h.mono le_rfl le_rfl hB

set_option maxHeartbeats 1200000 in
theorem Motion.add (h : Motion hh (2*k) b B V H) (g : Motion hh (2*k) c R T W)
    (hk : 1 ≤ k) (hb : 0 < b) (hc : 0 < c) :
    Motion hh (2*k) (min b c) (B+R) (V+T) (H+W) := by
  have h₁ : HasSum (fun r => (Hilbert.tests q).expand (box r) ((V+T) r))
      (summed q V + summed q T) := (h.left.add g.left).congr_fun fun r => by
    simp only [Pi.add_apply,← Meet.Correction.expand_apply,map_add]
  have h₂ : HasSum (fun r => (Hilbert.tests q).expand (box r) ((H+W) r))
      (summed q H + summed q W) := (h.right.add g.right).congr_fun fun r => by
    simp only [Pi.add_apply,← Meet.Correction.expand_apply,map_add]
  have he : summed q (V+T) = summed q V + summed q T := h₁.tsum_eq
  have hf : summed q (H+W) = summed q H + summed q W := h₂.tsum_eq
  constructor
  · rwa [he]
  · rwa [hf]
  rw [he,hf,add_sub_add_comm]
  exact Shifts.add (lt_min hb hc) hk (h.shift.mono le_rfl (min_le_left ..) le_rfl)
    (g.shift.mono le_rfl (min_le_right ..) le_rfl)

theorem centered (hk : 1 ≤ k) (hb : 0 < b) (hd : 0 < δ)
    (hv : Decays q 2 δ D V) (hh' : Decays q 2 δ D H)
    (ht : Shifts hh (2*k) b B (summed q V - summed q H)) :
    Motion hh (2*k) b B (Tier.zeroMean q V) (Tier.zeroMean q H) := by
  refine ⟨summed_hasSum hd (by decide : 1 ≤ 1) (Tier.zeroMean_decays (by decide) hv),
    summed_hasSum hd (by decide : 1 ≤ 1) (Tier.zeroMean_decays (by decide) hh'),?_⟩
  obtain ⟨a,ha⟩ := zeroMean_sum hd (by decide : 1 ≤ 1) hv
  obtain ⟨c,hc⟩ := zeroMean_sum hd (by decide : 1 ≤ 1) hh'
  have hg := Residual.shift_sub hk hb ht (Tier.constant_shifts hh (by omega) (a-c))
  rw [add_zero,sub_smul,← ha,← hc] at hg
  convert hg using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
