module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Reading

/-! Charge the comparison by the actual number of ancestors. The two implementations of the terminal approximation give the same numerical estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured

open Finset MeasureTheory Filter Network Network.Flow
open UniqueCFT.Report (Law)
open Real (exp)
open Initial (Truncation Margin cap)
open Activation (Record)
open Activation.Record (Reading Test ceiling vacuum charge series)
open scoped Classical Topology

variable {B r y t b C χ γ x z v u : ℝ} {Ω I Z : Type} [MeasurableSpace Ω]
    [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {n d : ℕ} {g : (I → Z) → ℝ}

theorem Resolved.cost (h : Resolved x z B r n v χ y d)
    (hr : Margin d C B γ y r) (hu : 0 ≤ u) (hn : (n:ℝ)+1 ≤ C*u)
    (hv : 0 ≤ v) (he : |z-v| ≤ Initial.variation B r n * v^χ) :
    |x-v| ≤ γ * exp u * v^χ := by
  have hp := Real.rpow_nonneg hv χ
  have hb : 0 ≤ cap B r n * v^χ :=
    mul_nonneg (mul_nonneg hr.bound (Real.exp_pos _).le) hp
  have hm : y * |x-z| ≤ 9 * (cap B r n * v^χ) * exp ((initialRate (y*r) d + y*r)*n) := by
    rcases h with ⟨f,g,hf,hg,ha⟩|ha
    · refine le_of_tendsto ((hf.sub hg).abs.const_mul y) ?_
      filter_upwards [ha] with i hi
      obtain ⟨W,S,hs⟩ := hi
      exact (S.error hr.positive hr.radius hr.initial hr.exponential hb (hs.trans hr.later)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (add_le_add le_rfl hs) (Nat.cast_nonneg n))) (by positivity))
    rw [mul_comm r y] at ha
    exact ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr.price hu hn) hp)
  rw [add_mul,div_mul_eq_mul_div]
  refine (abs_sub_le x z v).trans (add_le_add ?_ he)
  rw [le_div_iff₀ (zero_lt_one.trans_le hr.positive),mul_comm _ y]
  exact hm.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured
end
