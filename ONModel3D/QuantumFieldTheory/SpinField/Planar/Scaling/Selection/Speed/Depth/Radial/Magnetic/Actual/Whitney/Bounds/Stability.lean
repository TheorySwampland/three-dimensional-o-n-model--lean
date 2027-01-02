module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Radius
import Mathlib.Tactic.Positivity

/-! The degree fixes both the moment needed for replacing the tilt and the resulting linear loss in accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hz : ∀ S x, 0 < entries z S x} {ε C y : ℝ}

open Update.Clip (order)
open Actual.Update.Fibre (loss)

omit [Nonempty A] in
theorem lower {f : Word A N → ℝ} {i : ℕ}
    (hq : ∀ S x, 0 < entries q S x) (hk : 0 < k)
    (h : Moment (table q hq (box N)) (order d k) C f)
    (hi : i ∈ range (d+1)) :
    Moment (table q hq (box N)) (Update.Fibre.order i k) C f := by
  have hi' : input i k ≤ order d k :=
    (le_sup (f := fun i => input i k) hi).trans (le_max_right ..)
  have hk' : Update.Fibre.order i k ≤ order d k :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (reserve i))).trans hi'
  rw [moment_iff hq (Update.Fibre.order_pos i hk)]
  exact (Reverse.normAt_mono q hk' _).trans
    ((moment_iff hq ((Update.Fibre.order_pos i hk).trans_le hk') _).mp h)

def fee (d : ℕ) := ((d+1:ℕ):ℝ)*(∑ i ∈ range (d+1), loss i*4^i)

theorem stability (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (ht : K.push q = z)
    (hk : 0 < k) (hε : 0 ≤ ε)
    {A₀ B F G : Word A (combine N m) → ℝ}
    (ha : Moment (table q hq (box (combine N m))) (order d k) 1 A₀)
    (hb : Moment (table q hq (box (combine N m))) (order d k) 1 B)
    (hg : Moment (table q hq (box (combine N m))) (order d k) 1 G)
    (hd : Moment (table q hq (box (combine N m))) (order d k) ε (A₀-B))
    (he : Moment (table q hq (box (combine N m))) (order d k) ε (F-G)) :
    Moment (table z hz (box N)) k (fee d*ε)
      (fun x => WordJet.read d (Meet.Taylor.response (Nest.law hc hq N x) A₀ F) -
        WordJet.read d (Meet.Taylor.response (Nest.law hc hq N x) B G)) := by
  let R (i : ℕ) := loss i*4^i
  have hR (i : ℕ) : 0 ≤ R i := mul_nonneg (Update.Fibre.loss_nonneg _) (by positivity)
  have h' (i) (hi : i ∈ range (d+1)) :=
    (coefficient hc hq hz ht hk hε (lower hq hk ha hi) (lower hq hk hb hi) (lower hq hk hg hi)
      (lower hq hk hd hi) (lower hq hk he hi)).mono
        (mul_le_mul_of_nonneg_right (single_le_sum (f := R) (fun j _ => hR j) hi) hε)
  have hj := Moment.sum _ hk (mul_nonneg (sum_nonneg fun i _ => hR i) hε) h'
  rw [card_range,← mul_assoc] at hj
  refine hj.dom fun x => le_of_eq (congrArg abs ?_)
  rw [sum_sub_distrib,WordJet.read,WordJet.read]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds
end
