module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Assemble
import Mathlib.Tactic.Positivity

/-! The finite integrated response with a marked last test. On the actual likelihood it approximates the prefix score uniformly over observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Taylor (logChange)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {X I : Type} [Fintype X] {p q : Law X} {k t j : ℕ} {P : Precision} {E W : X → ℝ}

def prefixJet (p : Law X) (u : X → I) (t : ℕ) (E W : X → ℝ) :=
  ∑ i ∈ range (t+1), ((i:ℝ)+1)⁻¹ • Fibre.response p u i E W

theorem prefixJet_eq (p : Law X) (u : X → I) (t : ℕ) (E W : X → ℝ) :
    prefixJet p u t E W = expect p u W + markedJet p u t E W := by
  rw [prefixJet,markedJet,sum_Ico_eq_sub _ (by omega : 1 ≤ t+1),sum_range_one]
  simp only [Nat.cast_zero,zero_add,inv_one,one_smul,Fibre.response_zero]
  rw [add_comm (expect p u W),sub_add_cancel]

theorem logJet_prefix (p : Law X) (u : X → I) (t : ℕ) (E : X → ℝ) :
    logJet p u t E = prefixJet p u t E E := by
  funext x
  simp only [logJet,prefixJet,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm _ ((_+1:ℝ)⁻¹)]

theorem prefix_weight (i : ℕ) : |((i:ℝ)+1)⁻¹| ≤ 1 := by
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem JetClose.prefix (h : JetClose P t j p q) (hk : 0 < k)
    (hu : JetBudget P (t+1)) (hj : Fibre.order (t+1) k ≤ j)
    (hl : ∀ x, |logChange p q x| ≤ P.H^12) (he : ∀ x, |E x| ≤ P.H^12)
    (hd : Moment q j (P.err 40) (logChange p q - E)) (u : X → I) :
    Moment q k (P.err (12*(t+1)+43))
      (fun x => Balance.score p q u x - prefixJet q u t E E x) := by
  have hs := (h.score u).reduce_order hk ((order_self _ _).trans hj)
  rw [logJet_prefix] at hs
  have ht : Moment q k (P.err (12*(t+1)+42))
      (fun x => prefixJet q u t (logChange p q) (logChange p q) x - prefixJet q u t E E x) := by
    have hb : ((range (t+1)).card:ℝ) ≤ P.H := by
      rw [card_range]
      exact (Nat.cast_le.mpr (Nat.le_succ _)).trans hu.length
    let R := fun (i : ℕ) x => ((i:ℝ)+1)⁻¹ *
      (Fibre.response q u i (logChange p q) (logChange p q) x - Fibre.response q u i E E x)
    have hf (i) (hi : i ∈ range (t+1)) : Moment q k (P.err (12*(t+1)+41)) (R i) := by
      have hi' := mem_range.mp hi
      have hc := Moment.response_diff u hk (hu.degree i hi'.le)
        ((order_mono _ hi'.le).trans hj) hl he he hd hd
      refine (hc.relax (j := 12*(t+1)+41) (by omega)).dom fun x => ?_
      unfold R
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (prefix_weight _)
    simpa only [prefixJet,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← sum_sub_distrib,
      R,mul_sub] using Moment.total _ hk hb hf
  exact (hs.chain ht hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
