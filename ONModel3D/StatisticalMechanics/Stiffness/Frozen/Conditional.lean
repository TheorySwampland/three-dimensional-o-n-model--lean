module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Signal
import Mathlib.Tactic.Linarith

/-! The covariance of two signs at frozen amplitudes. It is nonnegative, a
limit of finite regions, and a measurable function of the amplitudes,
continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {a : A → Site → ℝ} {β η h K : ℝ}

/-- The covariance of two signs at frozen amplitudes, in infinite volume. -/
def signCovariance (β η : ℝ) (a : Site → ℝ) (x y : Site) : ℝ :=
  (∫ τ, sign (τ x) * sign (τ y) ∂(law β η a).toMeasure) -
    (∫ τ, sign (τ x) ∂(law β η a).toMeasure) * ∫ τ, sign (τ y) ∂(law β η a).toMeasure

theorem sign_mul_mem (b c : Bool) : sign b * sign c ∈ Set.Icc (-1:ℝ) 1 :=
  abs_le.mp (by rw [abs_mul, sign_abs, sign_abs, one_mul])

theorem covariance_nonneg {J : LatticeBond → ℝ} (hJ : ∀ e, 0 ≤ J e) (Λ : Finset Site)
    (g : Site → ℝ) (x y : Site) : 0 ≤ covariance Λ J g x y := by
  have hm (x : Site) : Monotone fun b : ↥Λ → Bool => sign (merge (fun _ => true) b x) := by
    refine fun b c hbc => sign_mono ?_
    by_cases hx : x ∈ Λ
    · rw [merge_in _ _ hx, merge_in _ _ hx]
      exact hbc _
    · rw [merge_out _ _ hx, merge_out _ _ hx]
  exact sub_nonneg.mpr ((associated_chance hJ Λ g fun _ => true).correlation _ _ (hm x) (hm y))

theorem covariance_le_two {J : LatticeBond → ℝ} (Λ : Finset Site)
    (g : Site → ℝ) (x y : Site) : covariance Λ J g x y ≤ 2 := by
  have h (F : (Site → Bool) → ℝ) (hF : ∀ ω, F ω ∈ Set.Icc (-1:ℝ) 1) :
      plus Λ J g F ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨(average_const (sum_chance Λ J g fun _ => true) (-1)).symm.trans_le
        (average_mono (fun b => (chance_pos _ _ _ _ b).le) fun b => (hF _).1),
      (average_mono (fun b => (chance_pos _ _ _ _ b).le) fun b => (hF _).2).trans_eq
        (average_const (sum_chance Λ J g fun _ => true) 1)⟩
  have h1 (b : Bool) : sign b ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp (sign_abs b).le
  have hx := h (fun ω => sign (ω x)) fun _ => h1 _
  have hy := h (fun ω => sign (ω y)) fun _ => h1 _
  have hxy := h (fun ω => sign (ω x) * sign (ω y)) fun _ => sign_mul_mem _ _
  have hp : |plus Λ J g (fun ω => sign (ω x)) * plus Λ J g fun ω => sign (ω y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.mpr hx) (abs_le.mpr hy) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  unfold covariance
  linarith only [hxy.2, (abs_le.mp hp).1]

theorem tendsto_covariance (hβ : 0 ≤ β) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    Tendsto (fun n => covariance (box n) (bond β a) (site η a) x y) atTop
      (𝓝 (signCovariance β η a x y)) := by
  have h {F : (Site → Bool) → ℝ} (hF : Continuous F) :=
    (tendsto_plus (bond_nonneg hβ ha) (site η a) hF).comp tendsto_box
  exact (h ((continuous_sign x).mul (continuous_sign y))).sub
    ((h (continuous_sign x)).mul (h (continuous_sign y)))

theorem signCovariance_nonneg (hβ : 0 ≤ β) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    0 ≤ signCovariance β η a x y :=
  ge_of_tendsto' (tendsto_covariance hβ ha x y) fun n =>
    covariance_nonneg (bond_nonneg hβ ha) (box n) _ x y

theorem signCovariance_le (hβ : 0 ≤ β) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    signCovariance β η a x y ≤ 2 :=
  le_of_tendsto' (tendsto_covariance hβ ha x y) fun n => covariance_le_two (box n) _ x y

omit [IsProbabilityMeasure P] in
theorem IsSignal.measurable_covariance (hs : IsSignal P a β η h K) (Λ : Finset Site)
    (x y : Site) : Measurable fun ω => covariance Λ (bond β (a ω)) (site η (a ω)) x y :=
  (hs.measurable_plus Λ (F := fun _ τ => sign (τ x) * sign (τ y)) fun _ => measurable_const).sub
    ((hs.measurable_plus Λ (F := fun _ τ => sign (τ x)) fun _ => measurable_const).mul
      (hs.measurable_plus Λ (F := fun _ τ => sign (τ y)) fun _ => measurable_const))

omit [IsProbabilityMeasure P] in
theorem IsSignal.measurable_signCovariance (hs : IsSignal P a β η h K) (hβ : 0 ≤ β)
    (x y : Site) : Measurable fun ω => signCovariance β η (a ω) x y :=
  measurable_of_tendsto_metrizable (fun n => hs.measurable_covariance (box n) x y)
    (tendsto_pi_nhds.mpr fun ω => tendsto_covariance hβ (fun z => (hs.range ω z).1) x y)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
