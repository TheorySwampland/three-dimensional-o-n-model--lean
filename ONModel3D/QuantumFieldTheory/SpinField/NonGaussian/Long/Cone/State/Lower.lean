module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Input

/-! A common lower bound for the first time mark. It fixes the product of the chain coefficient and the unit magnetic mass from below, uniformly over all joint limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter QFTInfra.Foundation Threshold
open Critical (Spacing)
open Harmonic (Limit.Joint Volume.mass)
open Bridge.Prediction (Shrink)
open Height.Wave (Space)
open Long.Profile (Selected)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Spacing → SpinConfiguration 2 → Field 2}
  {η ρ α d r s : ℝ} {M B : ℕ} {v : ℕ → ℕ} {f H : Space → ℝ} {h : Measure Space}

theorem Window.mono (h : Window f r) (hr : r ≤ s) : Window f s :=
  ⟨h.continuous,h.nonneg,fun x hx => h.outside x (hr.trans_lt hx)⟩

theorem green_even (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (y : Space) :
    lift (green ν v) (0-y) = lift (green ν v) y := by
  obtain ⟨μ,hg⟩ := green_yukawa h hη hη'
  have he : Harmonic.Magnetic.length (0-y).ofLp = Harmonic.Magnetic.length y.ofLp := by
    simp only [Harmonic.Magnetic.length,zero_sub,WithLp.toLp_ofLp,norm_neg]
  rw [lift,hg.radial,he,← hg.radial]
  rfl

theorem chain_one (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (hc : Continuous H) (h₀ : ∀ x, 0 ≤ H x) (h₁ : ∀ x, H x ≤ 1)
    (hl : ∀ x, ‖x‖ ≤ 1 → d ≤ H x) :
    α * d * ball (lift (green ν v)) 1 ≤ chain (potential α (green ν v)) (plateau 1) H 1 ∧
      chain (potential α (green ν v)) (plateau 1) H 1 ≤ α * ball (lift (green ν v)) 2 := by
  let G := lift (green ν v)
  let J := fun y : Space => α * G y * (plateau 1 y * H y)
  have he : chain (potential α (green ν v)) (plateau 1) H 1 = ∫ y, J y := by
    rw [chain,Nat.factorial_one,Nat.cast_one,one_mul,Function.iterate_one,step]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change α * lift (green ν v) (0-y) * _ * _ = _
    rw [green_even hj hη hη',mul_assoc]
  have hG : ∀ᵐ y : Space, 0 ≤ G y := green_nonneg hj hη hη'
  have hp (y : Space) := plateau_mem 1 y
  have hi (t : ℝ) : IntegrableOn J (Metric.ball 0 t) := by
    refine Integrable.mono' (((green_integrable hj hη.le t).const_mul α)) ?_ ?_
    · exact ((green_integrable hj hη.le t).aestronglyMeasurable.const_mul α).mul
        (((plateau_lipschitz 1).continuous.mul hc).aestronglyMeasurable)
    refine ae_restrict_of_ae (hG.mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hα.le hy) (mul_nonneg (hp y).1 (h₀ y)))]
    exact mul_le_of_le_one_right (mul_nonneg hα.le hy)
      ((mul_le_mul (hp y).2 (h₁ y) (h₀ y) zero_le_one).trans_eq (one_mul 1))
  have hz : (∫ y in Metric.ball (0:Space) 2, J y) = ∫ y, J y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [mem_ball_zero_iff,not_lt] at hy
    change α * G y * (plateau 1 y * H y) = 0
    rw [plateau_zero (s := 1) (by linarith),zero_mul,mul_zero]
  have hn : ∀ᵐ y : Space, 0 ≤ J y := hG.mono fun y hy =>
    mul_nonneg (mul_nonneg hα.le hy) (mul_nonneg (hp y).1 (h₀ y))
  rw [he,← hz,ball,ball,← integral_const_mul,← integral_const_mul]
  constructor
  · refine le_trans (integral_mono_ae ((green_integrable hj hη.le 1).const_mul _) (hi 1) ?_)
      (setIntegral_mono_set (hi 2) (ae_restrict_of_ae hn)
        (.of_forall fun y hy => Metric.ball_subset_ball one_le_two hy))
    filter_upwards [ae_restrict_of_ae hG,ae_restrict_mem measurableSet_ball] with y hy hm
    have hb := (mem_ball_zero_iff.mp hm).le
    change α*d*G y ≤ α * G y * (plateau 1 y * H y)
    rw [plateau_one hb,one_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hl y hb) (mul_nonneg hα.le hy)
  refine integral_mono_ae (hi 2) ((green_integrable hj hη.le 2).const_mul α)
    (ae_restrict_of_ae (hG.mono fun y hy => ?_))
  exact mul_le_of_le_one_right (mul_nonneg hα.le hy)
    ((mul_le_mul (hp y).2 (h₁ y) (h₀ y) zero_le_one).trans_eq (one_mul 1))

theorem first_lower_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Long.Profile.Scope ν η P) (hη : 0 < η) (hη' : η < 1/8)
    (hB : Shrink ν B) (hM : B*16 ≤ M) {R : Demand} (hs : LimitOn ν η M ρ R P) :
    ∃ n : ℕ, ∀ᶠ v in atTop, P v → ∀ S : Arrival, S.Ready M v →
      S.Wide R v → S.Small ν ρ v (1/((n:ℝ)+1)) →
        1/((n:ℝ)+1) ≤ S.moment ν v (plateau 4) (plateau 1) 1 := by
  obtain ⟨d,hd,hrow⟩ := Height.Local.mean hν
  refine select_on hν hw hη hη' (Q := fun n v S =>
    1/((n:ℝ)+1) ≤ S.moment ν v (plateau 4) (plateau 1) 1) fun k v S hk hj hv hS hr he => ?_
  let 𝒰 := hyperfilter ℕ
  have hu : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨α,hα,-,h,hh,ht⟩ := hs v hj hv 𝒰 hu S hS hr fun ε hε => (he ε hε).filter_mono hu
  have hf : IsFiniteMeasure h := ⟨hh.trans_lt ENNReal.one_lt_top⟩
  have hz : d ≤ ∫ x, plateau 2 x ∂h := by
    have hl := ht (plateau 2) (plateau 1) ((plateau_window 2).mono (by norm_num))
      ((plateau_window 1).mono (by norm_num)) 0
    simp only [chain,Nat.factorial_zero,Nat.cast_one,one_mul,Function.iterate_zero,id_eq,
      smear,sub_zero] at hl
    refine ge_of_tendsto hl (Eventually.filter_mono hu ?_)
    filter_upwards [hj.grows.eventually hrow,hj.selected] with i hi hsel
    have hq := (hS i).intact
    refine (hS i).mass_lower (by have := hB.1; omega) hd ?_ _
    exact hi (hsel.weak hη.le) hq.upper (hq.frame hB hν hM).2
  have hc := chain_one hj hη hη' hα (smear_lipschitz hh 4).continuous
    (fun x => (smear_mem hh 4 x).1) (fun x => (smear_mem hh 4 x).2)
    fun x hx => hz.trans (smear_lower (by linarith))
  have hp := (mul_pos (mul_pos hα hd) (ball_pos hj hη hη' one_pos)).trans_le hc.1
  have hl := ht (plateau 4) (plateau 1) ((plateau_window 4).mono (by norm_num))
      ((plateau_window 1).mono (by norm_num)) 1
  have hr := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk.tendsto_atTop
  exact ((hr.mono_left hu).eventually_lt hl hp).exists.imp fun i hi => le_of_lt hi

theorem first_lower (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8)
    (hB : Shrink ν B) (hM : B*16 ≤ M) {R : Demand} (hs : LimitAt ν η M ρ R) :
    ∃ n : ℕ, ∀ᶠ v in atTop, Selected ν η v → ∀ S : Arrival, S.Ready M v →
      S.Wide R v → S.Small ν ρ v (1/((n:ℝ)+1)) →
        1/((n:ℝ)+1) ≤ S.moment ν v (plateau 4) (plateau 1) 1 :=
  first_lower_on hν (Long.Profile.Scope.of_vanishing hν hF hW hη hη') hη hη' hB hM (hs.on _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
