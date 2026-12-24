module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The covariance of a prediction with a local reading of the signs, such as the
score, split into the contributions of larger and larger cubes around the site.
A contribution which reads only signs outside a cube gains a power of its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Color (shade Disintegrates)
open Directional (adjacent)
open scoped Topology ENNReal

variable {N : ℕ+} {β C : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {u v : SpinConfiguration N → ℝ} {η : SpinConfiguration N} {x : Site} {q r : ℕ}
  {K : Site → SpinConfiguration N → ℝ}

/-- Bounded readings of the signs in the unit cubes around the sites. -/
structure IsReading (g : Site → SpinConfiguration N → Signs → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  continuous : ∀ x, Continuous fun z : SpinConfiguration N × Signs => g x z.1 z.2
  reads : ∀ x η, ReadsSigns (g x η) (cell x 1)
  bound : ∀ x η ω, |g x η ω| ≤ B

theorem IsReading.continuous_right {g : Site → SpinConfiguration N → Signs → ℝ} {B : ℝ}
    (h : IsReading g B) (x : Site) (η : SpinConfiguration N) : Continuous (g x η) := by
  have h1 : Continuous fun ω : Signs => (η, ω) := continuous_const.prodMk continuous_id
  exact (h.continuous x).comp h1

theorem isReading_score (hβ : 0 ≤ β) : IsReading (score β E) (12 * β + 1) where
  pos := by linarith only [hβ]
  continuous x := by
    have hs (y : Site) : Continuous fun z : SpinConfiguration N × Signs => sign (z.2.1 y) :=
      (Frozen.continuous_sign y).comp (continuous_fst.comp continuous_snd)
    have ht (y : Site) : Continuous fun z : SpinConfiguration N × Signs => sign (z.2.2 y) :=
      (Frozen.continuous_sign y).comp (continuous_snd.comp continuous_snd)
    have ha (p : SpinSpace N) (y : Site) :
        Continuous fun z : SpinConfiguration N × Signs => Color.amplitude p z.1 y :=
      (continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp
        ((continuous_apply y).comp continuous_fst))).abs
    exact continuous_const.mul (continuous_finsetSum _ fun y _ =>
      (((ha E.p x).mul (ha E.q y)).mul ((ht x).mul (ht y))).sub
        (((ha E.q x).mul (ha E.p y)).mul ((hs x).mul (hs y))))
  reads x η := readsSigns_score x η
  bound x η ω := by linarith only [abs_score_le (E := E) hβ x η ω]

theorem signCov_sub (hu : Continuous u) (hv : Continuous v) {g : Signs → ℝ} (hg : Continuous g) :
    signCov β E η (lift E (fun σ => u σ - v σ) η) g =
      signCov β E η (lift E u η) g - signCov β E η (lift E v η) g := by
  have cu := continuous_lift_right (E := E) hu η
  have cv := continuous_lift_right (E := E) hv η
  have h1 : ∫ ω, lift E (fun σ => u σ - v σ) η ω * g ω ∂signLaw β E η =
      ∫ ω, lift E u η ω * g ω ∂signLaw β E η - ∫ ω, lift E v η ω * g ω ∂signLaw β E η := by
    have h := integral_sub (f := fun ω => lift E u η ω * g ω) (g := fun ω => lift E v η ω * g ω)
      (integrable_signs (β := β) (E := E) (cu.mul hg) η) (integrable_signs (cv.mul hg) η)
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun ω => sub_mul _ _ _)
  have h2 : ∫ ω, lift E (fun σ => u σ - v σ) η ω ∂signLaw β E η =
      ∫ ω, lift E u η ω ∂signLaw β E η - ∫ ω, lift E v η ω ∂signLaw β E η :=
    integral_sub (integrable_signs cu η) (integrable_signs cv η)
  rw [signCov, signCov, signCov, h1, h2]
  ring

/-- Split a covariance along a sequence of functions. -/
theorem abs_signCov_telescope {h : ℕ → SpinConfiguration N → ℝ} (hh : ∀ j, Continuous (h j))
    {g : Signs → ℝ} (hg : Continuous g) (J : ℕ) :
    |signCov β E η (lift E (h 0) η) g| ≤
      ∑ j ∈ Finset.range J, |signCov β E η (lift E (fun σ => h j σ - h (j+1) σ) η) g| +
        |signCov β E η (lift E (h J) η) g| := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have h1 := abs_sub_abs_le_abs_sub (signCov β E η (lift E (h J) η) g)
      (signCov β E η (lift E (h (J+1)) η) g)
    rw [← signCov_sub (hh J) (hh (J+1)) hg] at h1
    linarith only [ih, h1]

/-- The body of the bound of `HasSignWeight` at one environment. -/
def IsSignBound (β : ℝ) (E : Axes N) (q : ℕ) (C : ℝ) (K : Site → SpinConfiguration N → ℝ)
    (η : SpinConfiguration N) : Prop :=
  ∀ (x : Site) (r : ℕ) (B : Finset Site) (f g : Signs → ℝ),
    ReadsSigns f B → Disjoint B (cell x r) → ReadsSigns g (cell x 1) → (∀ ω, |g ω| ≤ 1) →
      |signCov β E η f g| ≤ C * ((r:ℝ) + 1) ^ (-(q:ℝ)) * K x η * √(∫ ω, f ω ^ 2 ∂signLaw β E η)

/-- The covariance of a local reading with a function of the spins far from the site. -/
theorem IsSignBound.far_le (h : IsSignBound β E q C K η) {g : Site → SpinConfiguration N → Signs → ℝ}
    {B : ℝ} (hg : IsReading g B) {T : Finset Site} (hu : DependsOn u (T : Set Site))
    (hT : Disjoint T (cell x r)) :
    |signCov β E η (lift E u η) (g x η)| ≤
      B * (C * ((r:ℝ) + 1) ^ (-(q:ℝ)) * K x η * root β E u η) := by
  have hc := hg.pos
  have h1 := h x r T (lift E u η) (fun ω => g x η ω / B) (readsSigns_lift hu η) hT
    (fun ω ζ hωζ => congrArg (· / B) (hg.reads x η ω ζ hωζ)) fun ω => by
      rw [abs_div, abs_of_pos hc, div_le_one hc]
      exact hg.bound x η ω
  have h2 : signCov β E η (lift E u η) (fun ω => g x η ω / B) =
      signCov β E η (lift E u η) (g x η) / B := by
    rw [signCov, signCov, sub_div, mul_div_assoc, integral_div]
    simp only [← mul_div_assoc, integral_div]
  rw [h2, abs_div, abs_of_pos hc, div_le_iff₀ hc] at h1
  exact h1.trans_eq (mul_comm _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
