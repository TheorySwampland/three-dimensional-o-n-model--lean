module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Cut
import Mathlib.Tactic.Ring

/-! Clip the two energy terms and the test in a polarized response at one common moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Finset UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {p : Law Ω} {P : Precision}
    {d k j : ℕ} {D W G Z D' W' G' Z' : Ω → ℝ} {c : ℝ}

theorem zero_cut (p : Law Ω) (P : Precision) (k : ℕ) : Fibre.Cut P p k 0 0 := by
  refine ⟨fun _ => (abs_zero.trans_le (P.pow_pos 5).le),?_⟩
  exact Moment.uniform p k (P.err_nonneg _) (fun _ => by simp [P.err_nonneg])

theorem combined_price (hj : 0 < j) (hc : |c| ≤ P.H)
    (hD : Fibre.Cut P p j D D') (hW : Fibre.Cut P p j W W') :
    Moment p j (P.H^12) (c • D + W) ∧ Moment p j (P.H^12) (c • D' + W') ∧
      Moment p j (P.err 12) (c • D + W - (c • D' + W')) := by
  have h₁ := (hD.price hj).mul P.pos.le (g := fun _ => c) (fun _ => hc)
  have h₂ := hD.error.mul P.pos.le (g := fun _ => c) (fun _ => hc)
  rw [← pow_succ'] at h₁
  rw [P.err_next] at h₂
  refine ⟨((h₁.add (hW.price hj) hj).mono ?_),
    Moment.uniform _ _ (P.pow_pos _).le ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (P.plus (i := 7) (j := 6) le_rfl le_rfl) zero_le_two).trans
      ((P.increase (by norm_num) _).trans (P.pow_mono (by decide)))
  · intro x
    exact (P.abs_add (scale_cap hc hD.uniform x) (hW.uniform x)).trans (P.pow_mono (by decide))
  refine ((h₂.join hW.error hj).relax (by decide : max (5+1) 5+1 ≤ 12)).dom fun x => ?_
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [add_sub_add_comm,mul_sub]

theorem cut_response (u : Ω → I) (hk : 0 < k) (hb : Fibre.Budget P d) (hc : |c| ≤ P.H)
    (hD : Fibre.Cut P p (Fibre.order d k) D D') (hW : Fibre.Cut P p (Fibre.order d k) W W')
    (hG : Fibre.Cut P p (Fibre.order d k) G G') :
    Moment p k (P.err (Fibre.exponent d)) (fun x =>
      Fibre.response p u d (c • D + W) G x - Fibre.response p u d (c • D' + W') G' x) := by
  obtain ⟨h₁,h₂,h₃⟩ := combined_price (Fibre.order_pos _ hk) hc hD hW
  have h₄ := hG.error.relax (by decide : 5 ≤ 12)
  rw [fibre_order] at h₁ h₂ h₃ h₄
  rw [Precision.err,mul_comm _ P.E] at h₃ h₄
  have h₀ := Fibre.change_bound u (n := d) (f := G) (g := G') hk P.positive.le h₁ h₂
    (Moment.uniform p _ (P.pow_pos 12).le fun x =>
      (hG.uniform x).trans (P.pow_mono (by decide))) h₃ h₄
  refine h₀.mono ?_
  · rw [fibre_exponent,Precision.err,pow_succ' P.H (12*(d+1)),pow_mul P.H 12 (d+1),
      pow_succ (P.H^12) d]
    refine (le_of_eq (by ring : Fibre.loss d*(4^d*P.E)*P.H^12*(P.H^12)^d =
      (Fibre.loss d*4^d) * ((P.H^12)^d*P.H^12*P.E))).trans ?_
    exact (mul_le_mul_of_nonneg_right hb.clipping
      (mul_nonneg (mul_nonneg (pow_nonneg (P.pow_pos _).le _) (P.pow_pos _).le)
        P.positive.le)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
