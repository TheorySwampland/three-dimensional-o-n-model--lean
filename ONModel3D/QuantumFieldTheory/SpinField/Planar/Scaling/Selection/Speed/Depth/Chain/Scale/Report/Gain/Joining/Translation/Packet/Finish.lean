module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the same terminal budget to get the nonzero unmarked denominator and the charged error for every marked ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Attach (Layers retained)
variable {z f z' : Reading} {b : Finset (Finset Site) → Reading} {w : Finset Site → ℂ}
    {R : Register Site} {j n k L : ℕ} {B c a K v : ℝ}

theorem ratio_error {x y t : ℂ} {q : ℝ} (hq : 1 ≤ q)
    (hy : q * ‖y-1‖ ≤ 1/2) (hx : q * ‖x-t‖ ≤ B/4) (ht : ‖t‖ ≤ B/4) :
    ‖x/y‖ ≤ B ∧ q * ‖x/y - t‖ ≤ B := by
  have hp : 0 ≤ B := by linarith only [ht,norm_nonneg t]
  have hn : 1/2 ≤ ‖y‖ := by
    have h := norm_sub_norm_le (1:ℂ) y
    rw [norm_one,norm_sub_rev] at h
    linarith only [h,(le_mul_of_one_le_left (norm_nonneg _) hq).trans hy]
  have h₀ : 0 < ‖y‖ := by linarith only [hn]
  have he := mul_le_mul_of_nonneg_left hn hp
  constructor
  · rw [norm_div,div_le_iff₀ h₀]
    linarith only [he,ht,(le_mul_of_one_le_left (norm_nonneg _) hq).trans hx,norm_sub_norm_le x t]
  rw [div_sub' (norm_pos_iff.mp h₀),mul_comm y t,norm_div,← mul_div_assoc,div_le_iff₀ h₀]
  have ha : ‖x-t*y‖ ≤ ‖x-t‖ + ‖t‖ * ‖y-1‖ := by
    rw [show x-t*y = x-t-t*(y-1) by ring,← norm_mul]
    exact norm_sub_le ..
  have hb := mul_le_mul_of_nonneg_left ha (zero_le_one.trans hq)
  rw [mul_add,mul_left_comm q ‖t‖] at hb
  linarith only [hp,hb,hx,ht,he,mul_le_mul_of_nonneg_left hy (norm_nonneg t)]



theorem terminal_ne {q : ℝ} {d : Finset Site → ℝ}
    (hq : 1 ≤ q) (hd : ∀ X, 0 ≤ d X)
    (hw : ∑ X ∈ S, q * d X ≤ Real.log (3/2)) (hz : z ∅ = 1)
    (hf : ∀ T ∈ packets H S, T ≠ ∅ → ‖z T‖ ≤ ∏ X ∈ T, d X) :
    total H S z ≠ 0 := by
  have ha := terminal (f := z) hq hd zero_le_one hw
    (fun T ht hn => by rw [one_mul]; exact hf T ht hn)
  intro he
  rw [he,hz,zero_sub,norm_neg,norm_one,mul_one] at ha
  linarith

theorem finish {d : Finset Site → ℝ} (hc : 0 ≤ c) (hd : ∀ X, 0 ≤ d X) (hs : D ⊆ S)
    (hw : ∑ X ∈ S, exp (c*k) * d X ≤ Real.log (3/2)) (hz : z ∅ = 1)
    (hu : ∀ T ∈ packets H S, T ≠ ∅ → ‖z T‖ ≤ ∏ X ∈ T, d X)
    (hf : ∀ T ∈ packets H D, ‖f T‖ ≤ B/4 * ∏ X ∈ T, d X) :
    Layers k n L B c v n R (value H S D z f) (f ∅) := by
  have ht := hf ∅ (empty_packet ..)
  rw [prod_empty,mul_one] at ht
  have hb := (norm_nonneg _).trans ht
  have hq : 1 ≤ exp (c*k) := Real.one_le_exp_iff.mpr (by positivity)
  have hy := terminal (f := z) hq hd zero_le_one hw
    (fun T ht hn => by rw [one_mul]; exact hu T ht hn)
  rw [hz] at hy
  have hx := terminal (f := f) hq hd hb
    ((sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => mul_nonneg (Real.exp_pos _).le (hd i))).trans hw)
    (fun T ht _ => hf T ht)
  have he := ratio_error hq hy (hx.trans (half_le_self hb)) ht
  exact .done he.1 he.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
