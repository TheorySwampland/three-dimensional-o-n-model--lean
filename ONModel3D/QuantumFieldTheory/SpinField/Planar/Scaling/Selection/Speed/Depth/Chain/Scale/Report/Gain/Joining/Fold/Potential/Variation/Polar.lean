module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Count
import Mathlib.Tactic.Ring

/-! Restore the full energy and test in the difference of the two possible marked positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Finset UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {p : Law Ω} {P : Precision}
    {d k j : ℕ} {D W G Z D' W' G' Z' : Ω → ℝ} {c : ℝ}

omit [Fintype Ω] in
theorem polar_sub (d : ℕ) (F G : ℕ → Ω → ℝ) :
    (fun x => polarSum d F x - polarSum d G x) =
      polarSum d (fun i x => F i x - G i x) :=
  polarSum_sub d F G id

theorem cut_slot (u : Ω → I) (hk : 0 < k) (hb : Fibre.Budget P (d+1))
    (hD : Fibre.Cut P p (Fibre.order (d+1) k) D D')
    (hW : Fibre.Cut P p (Fibre.order (d+1) k) W W')
    (hG : Fibre.Cut P p (Fibre.order (d+1) k) G G') :
    Moment p k (P.err (Fibre.exponent (d+1)+2)) (fun x =>
      singleSlot p u d D W G x - singleSlot p u d D' W' G' x) := by
  have h₁ : (2:ℝ)^d ≤ P.H :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : d ≤ d+1+1)).trans hb.recovery
  have h₂ : (d:ℝ) ≤ P.H := by
    have hd := Nat.lt_two_pow_self (n := d)
    exact le_trans (by exact_mod_cast hd.le : (d:ℝ) ≤ (2:ℝ)^d) h₁
  simp only [singleSlot_eq]
  rw [polar_sub]
  refine Moment.polar (i := Fibre.exponent (d+1)+1) hk h₁ ?_
  intro i hi
  have hc : |(i:ℝ)| ≤ P.H :=
    (abs_of_nonneg (Nat.cast_nonneg _)).trans_le ((Nat.cast_le.mpr hi).trans h₂)
  have ha := cut_response u hk hb hc hD hW hG
  have hb' := cut_response u hk hb hc hD (zero_cut p P _) hG
  rw [add_zero,add_zero] at hb'
  refine ((ha.diff hb' hk).relax (by omega)).dom fun x => ?_
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]

theorem cut_difference (u : Ω → I) (hk : 0 < k) (hb : Fibre.Budget P (d+1))
    (hD : Fibre.Cut P p (Fibre.order (d+1) k) D D')
    (hW : Fibre.Cut P p (Fibre.order (d+1) k) W W')
    (hG : Fibre.Cut P p (Fibre.order (d+1) k) G G')
    (hZ : Fibre.Cut P p (Fibre.order (d+1) k) Z Z') :
    Moment p k (P.err (Fibre.exponent (d+1)+3)) (fun x =>
      difference p D W G u Z d x - difference p D' W' G' u Z' d x) := by
  have h₁ := cut_slot u hk hb hD hW hG
  have h₂ := hb.cut hk u hD hZ
  refine ((h₁.diff h₂ hk).relax (by omega)).dom fun x => ?_
  simp only [difference,Pi.sub_apply]
  rw [sub_sub_sub_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
