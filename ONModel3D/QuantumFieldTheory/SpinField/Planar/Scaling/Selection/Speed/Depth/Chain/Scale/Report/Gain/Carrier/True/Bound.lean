module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Load
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Stable
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Logarithmic partition functions of one finite set of spins are
bounded and measurable. The bounds depend on the set and serve only for
integrability and for limits at a fixed block width. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Block (region)
open scoped Classical InnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L : ℕ} {κ : ℝ}

theorem one_bounded : IsBoundedObservable (fun _ : Ω => (1:ℝ)) :=
  ⟨measurable_const,1,fun _ => (abs_one).le⟩

theorem logZ_total (B : Finset Site) (σ : Ω) : logZ B σ = Real.log (total B (fun _ => 1) σ) := by
  simp only [logZ,total,one_mul]

theorem logZ_bound (B : Finset Site) (σ : Ω) : |logZ B σ| ≤ betaChi * (incidentBonds B).card := by
  let b := betaChi * ((incidentBonds B).card : ℝ)
  have hβ : 0 ≤ betaChi := NonGaussian.Threshold.betaChi_pos.le
  have h (η : Pattern 2 B) : Real.exp (-b) ≤ weight betaChi B (fun x => (σ x).val) η ∧
      weight betaChi B (fun x => (σ x).val) η ≤ Real.exp b := by
    rw [weight_fill]
    have hs : |∑ e ∈ incidentBonds B, ⟪(fillRegion B σ η e.1).val,
        (fillRegion B σ η (target e)).val⟫_ℝ| ≤ (incidentBonds B).card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ =>
        FixedCenter.Moderate.Compare.abs_inner_le_one _ _).trans_eq ?_)
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    refine ⟨Real.exp_le_exp.mpr ?_,Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₂ hβ)⟩
    exact (mul_neg _ _).symm.le.trans (mul_le_mul_of_nonneg_left h₁ hβ)
  have hi := integrable_total one_bounded B σ
  have : IsProbabilityMeasure (reference 2 B) := by unfold reference; infer_instance
  have hl : Real.exp (-b) ≤ total B (fun _ => 1) σ := by
    refine le_trans (by rw [integral_const,probReal_univ,one_smul]) (integral_mono
      (integrable_const (Real.exp (-b))) hi fun η => ?_)
    exact (h η).1.trans_eq (one_mul _).symm
  have hu : total B (fun _ => 1) σ ≤ Real.exp b := by
    refine le_trans (integral_mono hi (integrable_const (Real.exp b)) fun η =>
      (one_mul _).le.trans (h η).2) (by rw [integral_const,probReal_univ,one_smul])
  rw [logZ_total]
  have hp := (Real.exp_pos (-b)).trans_le hl
  refine abs_le.mpr ⟨(Real.le_log_iff_exp_le hp).mpr hl,(Real.log_le_iff_le_exp hp).mpr hu⟩

theorem measurable_logZ (B : Finset Site) : Measurable (logZ B) := by
  rw [show logZ B = fun σ => Real.log (total B (fun _ => 1) σ) from funext (logZ_total B)]
  exact (measurable_total one_bounded B).log

theorem measurable_mixed (B K J : Finset Site) : Measurable (mixed B K J) :=
  (((measurable_logZ _).sub (measurable_logZ _)).sub (measurable_logZ _)).add (measurable_logZ _)

theorem mixed_bounded (B K J : Finset Site) : ∃ C, ∀ σ, |mixed B K J σ| ≤ C := by
  let u (S : Finset Site) := betaChi * ((incidentBonds S).card : ℝ)
  refine ⟨u B + u (B \ K) + u (B \ J) + u (B \ (K ∪ J)),fun σ => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> exact logZ_bound _ σ

/-- A bounded change costs a factor in each moment. -/
theorem power_shift {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
    {X Y : Λ → ℝ} (hX : Measurable X) (hY : Measurable Y) {B D C : ℝ} (hB : ∀ p, |Y p| ≤ B)
    (hD : 0 ≤ D) (hd : ∀ p, |X p - Y p| ≤ D) {k : ℕ} (hC : (∫ p, |Y p|^k ∂μ) ≤ C) :
    Integrable (fun p => (1+|X p|)^k) μ ∧
      (∫ p, (1+|X p|)^k ∂μ) ≤ (1+D)^k * (2^k * (1+|C|)) := by
  have hYi : Integrable (fun p => |Y p|^k) μ :=
    Integrable.of_bound (hY.abs.pow_const _).aestronglyMeasurable (B^k) (.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_pow,abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB p) _)
  have hXY (p : Λ) : (1+|X p|)^k ≤ (1+D)^k * (2^k * (1+|Y p|^k)) := by
    have h₁ : 1+|X p| ≤ (1+D)*(1+|Y p|) := by
      have := (abs_sub_abs_le_abs_sub (X p) (Y p)).trans (hd p)
      nlinarith only [this,mul_nonneg hD (abs_nonneg (Y p))]
    have h₂ : (1+|Y p|)^k ≤ 2^k * (1+|Y p|^k) := by
      rcases le_total |Y p| 1 with h | h
      · refine (pow_le_pow_left₀ (by positivity) (show 1+|Y p| ≤ 2 by linarith only [h]) _).trans ?_
        exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
      · refine (pow_le_pow_left₀ (by positivity)
          (show 1+|Y p| ≤ 2*|Y p| by linarith only [h]) _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) h₁ _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hbi : Integrable (fun p => (1+D)^k * (2^k * (1+|Y p|^k))) μ :=
    (((integrable_const 1).add hYi).const_mul _).const_mul _
  have hb : Integrable (fun p => (1+|X p|)^k) μ := by
    refine hbi.mono' ((hX.abs.const_add 1).pow_const _).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hXY p
  refine ⟨hb,(integral_mono hb hbi hXY).trans ?_⟩
  rw [integral_const_mul,integral_const_mul,integral_add (integrable_const 1) hYi,
    integral_const,probReal_univ,one_smul]
  gcongr
  exact hC.trans (le_abs_self _)

/-- At a fixed width all inner logarithmic integrals of one set are bounded. -/
theorem load_bounded {P : Sensor A c L} (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1)
    (T : Finset Site) : ∃ C, ∀ (x : Site → A) (σ : Ω), |load P x T σ| ≤ C := by
  refine ⟨T.card * |Real.log κ| + betaChi * (incidentBonds (region c L T)).card,fun x σ => ?_⟩
  have h := load_bounds hκ hP hκ' x T σ
  have hl : |load P x T σ - logZ (region c L T) σ| ≤ T.card * |Real.log κ| := by
    rw [abs_of_nonpos h.2,abs_of_nonpos (Real.log_nonpos hκ.le hκ')]
    linarith only [h.1]
  calc
    |load P x T σ| = |(load P x T σ - logZ (region c L T) σ) + logZ (region c L T) σ| := by
      rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hl (logZ_bound _ σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
