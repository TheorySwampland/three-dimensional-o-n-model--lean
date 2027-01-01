module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! The initial register is charged once even at the empty support. The first paid power of every nonempty set covers the sum over excess degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (Two exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

open Physical.TreeLaw (gross)

variable {x : ℕ → N W} {C ρ : ℝ} {m : ℕ}
    (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2)
    (hx : ∀ j, x j ∈ grade D.used j)
    (hC : 0 ≤ C) (hp : ∀ j, ‖x j‖ ≤ exp θ.val*C^j)

include h hq hg hn hc hx hC hp

omit hC in
theorem Decoupled.raw_price (j : ℕ) :
    ‖continuation T θ (x j) t‖ ≤
      gross θ (q.mean g) (exponent F η c) (charge B δ η θ) t n / 4 * (δ⁻¹*C)^j := by
  have hq' := q.mean_nonneg fun i => (hg i).1
  have hδ := hq.positive
  rw [continuation_real,Complex.norm_real,Real.norm_eq_abs]
  refine (h.sum hq hg hn hc le_rfl _ (hx j)).2.trans ?_
  have hb : 4*(2*(q.mean g)^(exponent F η c)*(δ⁻¹)^j*‖x j‖) ≤
      4*(2*(q.mean g)^(exponent F η c)*(δ⁻¹)^j*(exp θ.val*C^j)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp j) (by positivity))
      (by positivity)
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq ?_
  rw [gross,mul_pow]
  ring

theorem Decoupled.divided_price
    (hρ : 2*(δ⁻¹*C) ≤ ρ) (hd : δ⁻¹*C*|t| ≤ 1/2)
    (ho : m = 0 → ∀ j, x (j+1) = 0) :
    ‖Record.divided T θ x m t‖ ≤
      gross θ (q.mean g) (exponent F η c) (charge B δ η θ) t n / 4 * ρ^m := by
  let b := gross θ (q.mean g) (exponent F η c) (charge B δ η θ) t n / 4
  have hb : 0 ≤ b := div_nonneg (Physical.TreeLaw.gross_nonneg
    (q.mean_nonneg fun i => (hg i).1)) (by norm_num)
  have hδ := hq.positive
  by_cases hm : m = 0
  · subst m
    rw [Record.divided,tsum_eq_single 0]
    · rw [Nat.zero_add,pow_zero,mul_one,pow_zero]
      simpa only [pow_zero] using h.raw_price hq hg hn hc hx hp 0
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp only [Nat.zero_add,ho rfl,continuation,map_zero,_root_.zero_apply,Complex.ofReal_zero,
      zero_mul,tsum_zero]
  have hs := hasSum_geometric_two.mul_left (b*(δ⁻¹*C)^m)
  unfold Record.divided
  refine (tsum_of_norm_bounded hs ?_).trans ?_
  · intro j
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (h.raw_price hq hg hn hc hx hp (m+j))
      (pow_nonneg (abs_nonneg t) _)).trans ?_
    change b * _ * _ ≤ _
    rw [pow_add,← mul_assoc,mul_assoc _ ((δ⁻¹*C)^j),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
  rw [mul_right_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hρ m)
  rw [mul_pow (2:ℝ) (δ⁻¹*C)]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hm) (by positivity)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
