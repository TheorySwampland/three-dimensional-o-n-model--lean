module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Price arbitrary subcollections of translates and retain the decay of discarded long interactions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy

open Finset PowerSeries WordJet
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open Chain.Scale.Report.Gain.Carrier (energy energy_word energy_support Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
variable {A : Type} {i j k r n N M : ℕ} {u v : Site} {d D c B δ : ℝ}
    {H : ℕ → Layers A} {I : Finset ℕ} {V : Finset Site}

open Chain.Scale.Report.Gain.Carrier (layer_size)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S y, 0 < entries q S y)

theorem term_price (hh : Homogeneous q) (hk : 0 < k) {G : Layers A}
    (h : layer_size q k G r ≤ D) (u : Site) (M : ℕ) :
    Moment (table q hq (box M)) k D (term G r u) := by
  by_cases he : τ u (box r) ⊆ box M
  · rw [show term (M := M) G r u = G r ∘ crop he from
      funext fun _ => dite_eq_left he]
    exact ((table_crop hq hh he).moment _).mpr ((Update.Ring.moment_iff hq hk _).mpr h)
  have hD := MeasureTheory.lpNorm_nonneg.trans h
  exact Moment.uniform _ _ hD fun x => by rw [term,dite_eq_right he,abs_zero]; exact hD

def base (k M : ℕ) (D : ℝ) := (k+1:ℝ)*((M+1:ℝ)*((2*M+1:ℝ)^3*D))

theorem base_pos (k M : ℕ) (hD : 0 < D) : 0 < base k M D := by
  unfold base
  positivity

theorem price (hh : Homogeneous q) (hr : 0 < r) (hD : 0 < D)
    (hi : I ⊆ range (M+1)) (hv : V ⊆ box M)
    (hf : ∀ i < k, ∀ t ∈ I, layer_size q r (H i) t ≤ D) (n : ℕ) :
    BoundedJet (table q hq (box n)) k r (base k M D) (sum H I V) := by
  refine Marginal.Correction.stack hr (by positivity) ?_
  intro i hi'
  cases i with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply,zero]
    exact Moment.uniform _ _ (by positivity) (fun _ => by rw [abs_zero]; positivity)
  | succ i =>
    simp only [succ]
    have h₁ : (I.card:ℝ) ≤ M+1 := by
      exact_mod_cast (card_le_card hi).trans_eq (card_range _)
    have h₂ : (V.card:ℝ) ≤ (2*M+1:ℝ)^3 := by
      have hc := card_le_card hv
      rw [box_card] at hc
      exact_mod_cast hc
    have hl (t : ℕ) (ht : t ∈ I) :=
      Moment.sum V hr hD.le (fun u _ => term_price hq hh hr (hf i hi' t ht) u n)
    exact (Moment.sum I hr (mul_nonneg (Nat.cast_nonneg _) hD.le) hl).mono
      (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂ hD.le) (by positivity) (by positivity))

theorem long_layer (hd : 0 < d) {G : Layers A}
    (h : Decays q r d D G) (ht : n ∉ radii (4*N)) :
    layer_size q r G n ≤ D * exp (-(d/4*(N:ℝ))) := by
  have he : exp (d*(n:ℝ))*layer_size q r G n ≤ D :=
    (h.summable.le_tsum n (fun i _ => mul_nonneg (Real.exp_nonneg _)
      MeasureTheory.lpNorm_nonneg)).trans h.bound
  have hn : (N:ℝ) ≤ 4*n := by
    unfold radii at ht
    rw [mem_range] at ht
    exact_mod_cast (show N ≤ 4*n by omega)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ MeasureTheory.lpNorm_nonneg) he
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hn hd.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy
end
