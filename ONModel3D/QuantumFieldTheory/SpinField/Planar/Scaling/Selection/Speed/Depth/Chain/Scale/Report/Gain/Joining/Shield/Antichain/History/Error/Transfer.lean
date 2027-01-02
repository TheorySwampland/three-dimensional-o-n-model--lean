module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge the true initial discrepancy, the entire attached expansion, and its empty continuation separately. One unit of the amplification is left for the fixed inner word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Precision (Layer remaining schedule)
open Physical.Stationary.Measured (Resolved)
open Initial (cap)
open Real (exp)
variable {D h w : ℕ} {y r B b a χ C δ x z z₀ : ℝ}

open Turn
open Turn.Draw (Marked)
open Precision.Partition (Objects Region payment)
open Translation.Packet (capacity packets)
variable {E : ℕ → Objects} {cost : ℕ → Finset Site → ℝ} {H : ℝ}
    {P : ℕ → Register Site → ℝ → ℝ → Prop}
    {R : Register Site} {v : ℕ → ℝ}
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log)
open Translation.Packet (allowance)
variable {q K : ℝ} {M : ℕ} {G : ℕ → Finset Site → ℝ → ℝ → Prop}

theorem Carried.deviation (h₀ : Carried A H E (envelope m M q K) h B G)
    (hc : Cluster L ℓ N A l) (hn : (names L ℓ l A).card ≤ n)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B)
    (hs : ∀ j < h, ∀ X ∈ E j, Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hK : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M)
    (h₁ : G 0 ∅ x z₀) (hy : 1 ≤ y) (ht : y*r ≤ 1)
    (hf : 2*w*(Translation.Packet.allowance m H*K) ≤ r) :
    y*|x-z₀| ≤ B * exp (y*r*n) := by
  have hA : 0 ≤ Translation.Packet.allowance m H :=
    mul_nonneg (Nat.cast_nonneg _) (Precision.Count.fee_pos H 2).le
  have hl := h₀.transfers.first hH hw hB hs hq ha hK hb hM (traced_initial h₁)
  have hC := mul_nonneg hA hK
  have hδ : (0:ℝ) ≤ 1 := zero_le_one
  have hd := budget (w:=w) (r:=r) (zero_le_one.trans hy) hC hδ (by rw [mul_one]; exact hf) h
  have hpay := (parent_price A h).trans ((reserved hc).trans hn)
  have hx := hl.stopped (fun j => by unfold schedule; positivity)
    (zero_le_one.trans hy) (hd.trans ht) hpay
  exact (hx.error hy hB).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))) hB)

theorem resolved_between {x₀ : ℝ}
    (hy : 1 ≤ y) (hr : 0 ≤ r) (hB : 0 ≤ B) (hp : B ≤ 4*(cap b r n * a^χ))
    (h₁ : y * |x-x₀| ≤ cap b r n * a^χ)
    (h₂ : y * |x₀-z₀| ≤ B * exp (y*r*n))
    (h₃ : y * |z₀-z| ≤ B * exp (y*r*n)) :
    Resolved x z b r n a χ y D := by
  have hy₀ := zero_le_one.trans hy
  have hC : 0 ≤ cap b r n * a^χ := by linarith only [hp,hB]
  have h₀ : 1 ≤ exp (y*r*n) := Real.one_le_exp (by positivity)
  have he := h₁.trans (le_mul_of_one_le_right hC h₀)
  have hm := multiplier_pos
  have hi : 0 ≤ initialRate (y*r) D := by unfold initialRate; positivity
  have hh : y*r ≤ initialRate (y*r) D + r*y := by rw [mul_comm r]; exact le_add_of_nonneg_left hi
  refine Or.inr ?_
  refine (mul_le_mul_of_nonneg_left ((abs_sub_le x x₀ z).trans
    (add_le_add_right (abs_sub_le x₀ z₀ z) _)) hy₀).trans ?_
  rw [mul_add,mul_add]
  refine (add_le_add he (add_le_add h₂ h₃)).trans ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul (by linarith only [hp]) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))) (Real.exp_pos _).le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
