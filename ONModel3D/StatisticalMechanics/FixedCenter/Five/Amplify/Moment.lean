module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Maximum
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Entropy
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Base
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Ratio

/-! The forward change of variables and the truncation error use the same
exponential test. A larger penalty per exceptional site still suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open MeasureTheory
open Split (Box base plus mass law density base_weight)
open Moderate.Exchange (tableGain_double tableGain_nonneg)
open Change (Moment Relative)
open Transport (volumeDensity)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D p C t L B : ℝ} {d : V → ℝ}

theorem price_antitone (u v : E → V) (J s : E → ℝ) (d w : V → ℝ) (hL : C ≤ L) :
    price u v J s d L w ≤ price u v J s d C w := by
  obtain ⟨S, he⟩ := exists_price u v J s d L w
  rw [he]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg S.card)) _).trans
    (le_price _ _ _ _ _ _ _ _)

theorem price_double (h : Network u v J D) (s : E → ℝ) (d : V → ℝ) (L : ℝ) (w : V → ℝ) :
    price u v J s d L w ≤ price u v J (fun e => 2 * s e) d L w := by
  obtain ⟨S, he⟩ := exists_price u v J s d L w
  rw [he]
  refine le_trans ?_ (le_price _ _ _ _ _ _ _ S)
  rw [A, A, Angular.F_eq h s, Angular.F_eq h (fun e => 2 * s e)]
  linarith only [tableGain_double (u := u) (v := v) h.strength s (raised S d w),
    tableGain_nonneg (u := u) (v := v) h.strength s (raised S d w)]

theorem moment_of_le (h : Network u v J D) (s : E → ℝ) (L : ℝ)
    {f : (V → ℝ) → ℝ} (hm : Moment (law d (base u v J d)) f B)
    (hl : ∀ w, price u v J s d L w ≤ f w) :
    Moment (law d (base u v J d)) (price u v J s d L) B :=
  ⟨(continuous_price h s d L).measurable.aemeasurable,
    (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hl w))).trans
      hm.bound⟩

/-- Both angular tests can be paid for by the same mass of the tilted box. -/
theorem price_moments (D : ℝ) {p : ℝ} (hp : 1 < p) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ}
      {d : V → ℝ}, Network u v J D → Box d → ∀ (s : E → ℝ) {t L : ℝ},
        0 < t → C - Real.log t ≤ L →
        let μ := law d (base u v J d)
        let M := Real.log (mass d (plus u v J (fun e => 2*p*s e) d) / mass d (base u v J d))
        Moment μ (price u v J s d L) (M / p + t * Fintype.card V) ∧
        Moment μ (price u v J (fun e => 2*s e) d L) (M / p + t * Fintype.card V) := by
  obtain ⟨C, hC, hf⟩ := price_bound D hp
  refine ⟨C, hC, ?_⟩
  intro V E _ _ _ u v J d h hd s t L ht hL μ M
  have : IsProbabilityMeasure μ := (base_weight u v J d).prob hd
  let y := fun e => 2 * s e
  have hm := hf h hd y t ht
  rw [show (fun e => p * y e) = (fun e => 2 * p * s e) by funext e; unfold y; ring] at hm
  have hi : Integrable (fun w => Real.exp (price u v J y d (C - Real.log t) w)) μ :=
    (base_weight u v J d).integrable hd (continuous_price h y d _).rexp.continuousOn
  have hu : Moment μ (price u v J y d L) (M / p + t * Fintype.card V) :=
    moment_of_le h y L ((Moment.log hi).mono hm) (fun w => price_antitone u v J y d w hL)
  exact ⟨moment_of_le h s L hu (price_double h s d L), hu⟩

theorem log_mass_nonneg (h : Network u v J D) (hd : Box d) (s : E → ℝ) :
    0 ≤ Real.log (mass d (plus u v J s d) / mass d (base u v J d)) :=
  Real.log_nonneg ((one_le_div ((base_weight u v J d).mass_pos hd)).mpr
    (Chain.mass_base_le h hd s))

variable {ν : Measure (V → ℝ)} [IsProbabilityMeasure ν] {s : E → ℝ} {R : ℝ}

theorem integrable_price (h : Network u v J D) (hd : Box d) (s : E → ℝ) (L : ℝ)
    (hw : ∀ᵐ w ∂ν, w ∈ Set.Icc 0 d) : Integrable (price u v J s d L) ν :=
  Angular.integrable_box (w := id) aestronglyMeasurable_id
    (hw.mono fun _ hx => ⟨hx.1, hx.2.trans hd.small⟩) (continuous_price h s d L)

/-- Pass from the exponential test in the ordinary law to the first moment
along a segment with the entropy data supplied by the angular chain rule. -/
theorem expected_price (h : Network u v J D) (hd : Box d)
    (hm : Moment (law d (base u v J d)) (price u v J s d L) B)
    (ha : ν ≪ volume) (hw : ∀ᵐ w ∂ν, w ∈ Set.Icc 0 d)
    (hi : Integrable (fun x => Real.log (volumeDensity ν x / density d (base u v J d) x)) ν)
    (he : (∫ x, Real.log (volumeDensity ν x / density d (base u v J d) x) ∂ν) ≤ R) :
    (∫ w, price u v J s d L w ∂ν) ≤ B + R := by
  have : IsProbabilityMeasure (law d (base u v J d)) := (base_weight u v J d).prob hd
  have hb := (base_weight u v J d).hasDensity hd
  have hac := Chain.ac_of_density hb measurableSet_Icc ha hw
  have heq := Chain.llr_eq_log_ratio hb isCompact_Icc hac
  have hr := Relative.of_ac hac (hi.congr heq.symm)
  refine (hr.variation hm (integrable_price h hd s L hw) (.of_forall fun _ => le_rfl)).trans
    (add_le_add le_rfl ?_)
  exact (integral_congr_ae heq).le.trans he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
