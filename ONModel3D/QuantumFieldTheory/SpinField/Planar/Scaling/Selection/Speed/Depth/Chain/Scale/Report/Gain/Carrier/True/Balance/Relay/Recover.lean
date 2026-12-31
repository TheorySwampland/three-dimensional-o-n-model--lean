module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Jet
import Mathlib.Tactic.Ring

/-! Remove the bounded tilt and both cuts simultaneously in the marked jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Recovery.Layer.Band.Tree (le_combine)
variable {U Z : Type} [Fintype U] {J : Word A m → Law U} {z : Word A m × U → Z}
    {t l : ℕ} {e y : ℝ} {E F : Word (Word A m × U) N → ℝ}

theorem Annuli.recover (h : Annuli P (Ring.record hq J N) z k s (t+1))
    (hh : Homogeneous q) (hk : 0 < k) (hu : JetBudget P (t+1))
    (hj : Fibre.order (t+1) k ≤ j) (hs : 16 ≤ s)
    (hn : 7*Ring.radius s (t+1) ≤ n) (hN : Ring.cover (t+1) s ≤ N)
    (hw : Within P (combine N m))
    (he : 0 < e) (hy : y ≤ P.H) (hH : Decays q ((P.reserve+1)*j) e y H)
    (ht : exp (-(e*s)) ≤ P.E) (hF : ∀ x, |F x| ≤ P.H^6)
    (hd : Boundary P (Ring.record hq J N) j n F (energy (stub P H s) (combine N m) ∘ Fibre.fine))
    (hE : ∀ x, |E x| ≤ P.H^12)
    (h₀ : Moment (Ring.record hq J N) j (P.err 40) (F-E)) :
    Moment (Ring.record hq J N) k (P.err (12*(t+2)+43)) (fun x =>
      markedJet (Ring.record hq J N) (terminal z) t E (placed (cellHistory P m s H) N 0) x -
      markedJet (Ring.record hq J N) (terminal z) t
        (energy H (combine N m) ∘ Fibre.fine) (central m N H ∘ Fibre.fine) x) := by
  let W := (placed (cellHistory P m s H) N 0 : Word (Word A m × U) N → ℝ)
  have hW : ∀ x, |W x| ≤ P.H^12 := by
    have hr := Ring.radius_le s (t+1)
    unfold Ring.cover at hN
    have hc := hw.lower ((show s ≤ N by omega).trans (le_combine N m))
    have hm := hw.lower (show m ≤ combine N m from Nat.le_add_left _ _)
    exact placed_bound (P.pow_pos _).le (g := cellHistory P m s H)
      (fun x => (chunk_bound hm hc H _).trans (P.pow_mono (by decide))) N 0
  let L := Ring.record hq J N
  let R (i : ℕ) (x : Word (Word A m × U) N) :=
    ((i:ℝ)+1)⁻¹ * (Fibre.response L (terminal z) i E W x -
      Fibre.response L (terminal z) i (energy H (combine N m) ∘ Fibre.fine)
        (central m N H ∘ Fibre.fine) x)
  have hr (i) (hi : i ∈ Ico 1 (t+1)) : Moment L k (P.err (12*(t+2)+42)) (R i) := by
    have hi' := (mem_Ico.mp hi).2.le
    have hh₁ := Moment.response_diff (terminal z) hk (hu.degree _ hi')
      ((order_mono k hi').trans hj) (fun x => (hF x).trans (P.pow_mono (by decide))) hE hW h₀
      (Moment.error_zero _ _ _ _ W)
    have hh₂ := h.uncut hh hk hu hj hs hn hN hw he hy hH ht hF hd hi'
    refine ((hh₁.reverse.chain hh₂ hk).relax (j := 12*(t+2)+42) (by rw [fibre_exponent]; omega)).dom ?_
    intro x
    unfold R
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (prefix_weight i)
  have ha : ((Ico 1 (t+1)).card:ℝ) ≤ P.H := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (by omega : t+1-1 ≤ t+1+1)).trans hu.length
  simpa only [markedJet,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← sum_sub_distrib,
    R,L,W,mul_sub] using Moment.total _ hk ha hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
