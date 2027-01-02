module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Increase

/-! Keep the initial and terminal relay on the same pair of enlarged prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Finset Real
open Translation.Packet (mem_packets)
open Shield.Final.Fair (increased_fee)
open scoped Classical

variable {m N : ℕ} {H C D d : ℝ} {U : ℕ → Finset Site}
    {G : ℂ → Finset Site → ℂ} {t : ℂ}

theorem Terminal.increase (h : Terminal m H U N G t C D) (hd : 0 ≤ d) :
    Terminal m H U N G t (exp (3*d)*C) (exp (3*d)*D) := by
  intro T ht he
  refine (h T ht he).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
  intro X hx
  have hn := ((mem_packets.mp ht).2.connected X hx).1
  simp only [lastCost,Translation.Packet.weight,norm_mul]
  rw [← increased_fee d C D (N+1) hn]
  refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) ?_) (norm_nonneg _)
  exact Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num) hd) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
