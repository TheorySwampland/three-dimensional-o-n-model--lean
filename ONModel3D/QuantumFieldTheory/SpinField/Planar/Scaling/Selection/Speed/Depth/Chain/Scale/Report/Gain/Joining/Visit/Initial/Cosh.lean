module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Summing the two opposite real exponential series gives a positive integrable majorant for the local characteristic function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Metric Critical
open Flow.Slot (Local Mass point)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product)
open Packing (Points cube)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d Δ σ : ℝ}
    {μ : FieldLaw 2} {Z : Field 2 → ℝ} {L : Table.Map (Local F u)}
    {g : Layout F u q} {η : Wide} {Y : A → Mass F u} {T : Reader A}

open Stress.Shear.Net.Law (integrable_power)

def seriesTest (μ : FieldLaw 2) (g : SpinTest 2) : Prop :=
  Summable (fun n : ℕ => (n.factorial:ℝ)⁻¹ * ∫ ω, (ω g)^n ∂μ.toMeasure)

private theorem positive_sum (f : ℕ → Field 2 → ℝ)
    (hf : ∀ n, Integrable (f n) μ.toMeasure) (hn : ∀ n ω, 0 ≤ f n ω)
    (h₀ : 0 < ∫ ω, f 0 ω ∂μ.toMeasure)
    (hs : Summable fun n => ∫ ω, f n ω ∂μ.toMeasure) :
    Integrable (fun ω => ∑' n, f n ω) μ.toMeasure := by
  have h := hasSum_integral_of_summable_integral_norm hf (by
    simp only [Real.norm_of_nonneg (hn _ _)]
    exact hs)
  exact Integrable.of_integral_ne_zero (h₀.trans_le
    (le_hasSum h 0 fun n _ => integral_nonneg (hn n))).ne'

theorem integrable_exp (hp : Collision.HasProducts μ) {f : SpinTest 2}
    (hf : seriesTest μ f) (hg : seriesTest μ (-f)) :
    Integrable (fun ω => Real.exp (ω f) + Real.exp (ω (-f))) μ.toMeasure := by
  let e := fun (f : SpinTest 2) (n : ℕ) (ω : Field 2) => (n.factorial:ℝ)⁻¹ * (ω f)^n
  have hi (f : SpinTest 2) (n : ℕ) : Integrable (e f n) μ.toMeasure :=
    (integrable_power hp f n).const_mul _
  have ha (f : SpinTest 2) (ω : Field 2) : HasSum (fun n => e f n ω) (Real.exp (ω f)) := by
    rw [Real.exp_eq_exp_ℝ]
    refine (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun n => ?_
    rw [div_eq_inv_mul]
  have h : Integrable (fun ω => ∑' n, (e f n ω + e (-f) n ω)) μ.toMeasure := by
    refine positive_sum (fun n ω => e f n ω + e (-f) n ω) (fun n => (hi _ n).add (hi _ n))
      (fun n ω => ?_) ?_ ?_
    · unfold e
      rw [map_neg,← mul_add]
      apply mul_nonneg (by positivity)
      rcases Nat.even_or_odd n with h|h
      · rw [h.neg_pow]
        exact add_nonneg (h.pow_nonneg _) (h.pow_nonneg _)
      · rw [h.neg_pow,add_neg_cancel]
    · simp [e]
    · refine (Summable.add hf hg).congr fun n => ?_
      rw [integral_add (hi _ n) (hi _ n)]
      simp only [e,integral_const_mul]
  exact h.congr (Filter.Eventually.of_forall fun ω => ((ha f ω).add (ha (-f) ω)).tsum_eq)

theorem exponential (hp : Collision.HasProducts μ)
    (h : ∀ f : SpinTest 2, Supported q f → seriesTest μ f) : Bounded q μ := by
  refine ⟨hp,fun f hf => ?_⟩
  let g := (2 : ℝ) • f
  have hg : Supported q g := (tsupport_smul_subset_right (fun _ => (2:ℝ)) ⇑f).trans hf
  have hm : Supported q (-g) := by simpa [Supported] using hg
  rw [memLp_two_iff_integrable_sq (continuous_eval_const f).abs.rexp.aestronglyMeasurable]
  refine (integrable_exp hp (h g hg) (h _ hm)).mono'
    ((continuous_eval_const f).abs.rexp.pow 2).aestronglyMeasurable ?_
  filter_upwards with ω
  change ‖Real.exp |ω f| ^ 2‖ ≤ Real.exp (ω g) + Real.exp (ω (-g))
  rw [Real.norm_of_nonneg (sq_nonneg _),sq,← Real.exp_add,← two_mul,map_neg]
  dsimp only [g]
  rw [map_smul,smul_eq_mul]
  rcases le_total 0 (ω f) with hpos|hneg
  · rw [abs_of_nonneg hpos]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos hneg,mul_neg]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end
