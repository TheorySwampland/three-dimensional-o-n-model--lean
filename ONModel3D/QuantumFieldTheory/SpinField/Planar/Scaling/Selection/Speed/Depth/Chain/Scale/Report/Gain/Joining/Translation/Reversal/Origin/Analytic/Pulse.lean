module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed analytic multiplier and a bounded normalized insertion give a bound for every coefficient of the reflected source. The dilation factors remain exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Valuation (reduction reduction_surjective)
open scoped Classical Topology

variable {f g : ℝ → ℝ} {K L C B : ℝ} {n : ℕ}

theorem analytic_budget (hf : AnalyticAt ℝ f 0) :
    ∃ C ≥ (1:ℝ), Budget f C C := by
  obtain ⟨C,hC,h⟩ := ray_bound hf
  have hp := zero_le_one.trans hC
  refine ⟨C,hC,hf,hp,hp,fun n => ?_⟩
  simpa only [Real.norm_eq_abs,add_comm 1,pow_succ] using h n

theorem pulse_budget (hf : Budget f K C) (hg : Budget g L B)
    (hK : 1 ≤ K) (j : Fin (n+1)) {a d u : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (h : a ≤ 2*u) :
    |remainder n j (a^6 • (Probe.jet n f * (d • Probe.jet n g)))| ≤
      ((2 * max K L)^n * (2^6 * d * (C * B))) * u^6 := by
  have hn := one_le_mul_of_one_le_of_one_le one_le_two (hK.trans (le_max_left K L))
  have hh := (hf.mul hg).remainder_le hn j
  rw [Probe.jet_mul hf.analytic hg.analytic] at hh
  rw [mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
    abs_of_nonneg (pow_nonneg ha _),abs_of_nonneg hd]
  refine (mul_le_mul (pow_le_pow_left₀ ha h 6) (mul_le_mul_of_nonneg_left hh hd)
    (mul_nonneg hd (abs_nonneg _)) (pow_nonneg (ha.trans h) _)).trans_eq ?_
  ring

theorem finite_budget {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ C ≥ (1:ℝ), ∀ i, Budget (f i) C C := by
  choose C hC h using fun i => analytic_budget (hf i)
  obtain ⟨L,hL⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 L,le_max_left ..,fun i => ?_⟩
  have he : C i ≤ max 1 L := (hL ⟨i,rfl⟩).trans (le_max_right ..)
  exact (h i).mono he he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
