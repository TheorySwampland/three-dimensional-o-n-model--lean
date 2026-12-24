module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Colour
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Score
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A smooth cutoff which removes the angles near the ends of the quadrants at finitely
many sites, continuity/balance.md, after (4). Its derivative, multiplied by the
two amplitudes, is bounded uniformly in the width of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter
open Color
open Mark (Axes)
open Stiffness.Span (sway)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {E : Axes N} {S : Finset Site} {δ : ℝ} {x k : Site} {η : SpinConfiguration N}

/-- A smooth step from zero at one to one at two. -/
def ramp (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem contDiff_ramp : ContDiff ℝ 1 ramp :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem ramp_mem (t : ℝ) : ramp t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem ramp_zero {t : ℝ} (h : t < 1) : ramp t = 0 ∧ deriv ramp t = 0 := by
  refine ⟨Real.smoothTransition.zero_of_nonpos (by linarith), ?_⟩
  have h1 : ramp =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp hs])
  rw [h1.deriv_eq, deriv_const]

theorem ramp_one {t : ℝ} (h : 2 < t) : ramp t = 1 ∧ deriv ramp t = 0 := by
  refine ⟨Real.smoothTransition.one_of_one_le (by linarith), ?_⟩
  have h1 : ramp =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.mp hs])
  rw [h1.deriv_eq, deriv_const]

theorem continuous_deriv_ramp : Continuous (deriv ramp) := contDiff_ramp.continuous_deriv le_rfl

theorem exists_ramp_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |t * deriv ramp t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0:ℝ) 2)
    (f := fun t => t * deriv ramp t) (continuous_id.mul continuous_deriv_ramp).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
  by_cases h : t ≤ 2
  · exact (hM t ⟨ht, h⟩).trans (le_max_left _ _)
  · rw [(ramp_one (not_le.mp h)).2, mul_zero, abs_zero]
    exact le_max_right _ _

/-- The product of the two coordinates of a spin. -/
def cross (E : Axes N) (k : Site) (η : SpinConfiguration N) : ℝ :=
  ⟪E.p, (η k).val⟫_ℝ * ⟪E.q, (η k).val⟫_ℝ

theorem continuous_cross (E : Axes N) (k : Site) : Continuous (cross E k) :=
  (Span.continuous_coordinate E.p k).mul (Span.continuous_coordinate E.q k)

theorem hasDerivAt_cross (E : Axes N) (k : Site) (η : SpinConfiguration N) :
    HasDerivAt (fun θ => cross E k (swirlAt E k θ η))
      (⟪E.p, (η k).val⟫_ℝ ^ 2 - ⟪E.q, (η k).val⟫_ℝ ^ 2) 0 := by
  let p := ⟪E.p, (η k).val⟫_ℝ
  let q := ⟪E.q, (η k).val⟫_ℝ
  have e : (fun θ => cross E k (swirlAt E k θ η)) = fun θ =>
      (p * Real.cos θ - q * Real.sin θ) * (p * Real.sin θ + q * Real.cos θ) := by
    funext θ
    rw [cross, swirlAt, Function.update_self]
    exact congrArg₂ (· * ·) (E.p_join _ _ _) (E.q_join _ _ _)
  rw [e]
  have h1 := (((Real.hasDerivAt_cos 0).const_mul p).sub ((Real.hasDerivAt_sin 0).const_mul q)).mul
    (((Real.hasDerivAt_sin 0).const_mul p).add ((Real.hasDerivAt_cos 0).const_mul q))
  refine h1.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Real.sin_zero, Real.cos_zero]
  change _ = p ^ 2 - q ^ 2
  ring

theorem cross_swirl_ne (h : k ≠ x) (θ : ℝ) (η : SpinConfiguration N) :
    cross E k (swirlAt E x θ η) = cross E k η := by
  rw [cross, cross, swirlAt, Function.update_of_ne h]

/-- The cutoff at the sites of S with the width δ. -/
def fence (E : Axes N) (S : Finset Site) (δ : ℝ) (η : SpinConfiguration N) : ℝ :=
  ∏ k ∈ S, ramp (cross E k η / δ)

/-- The quadrant derivative of the cutoff. -/
def fenceSlope (E : Axes N) (S : Finset Site) (δ : ℝ) (x : Site) (η : SpinConfiguration N) : ℝ :=
  if x ∈ S then deriv ramp (cross E x η / δ) *
    ((⟪E.p, (η x).val⟫_ℝ ^ 2 - ⟪E.q, (η x).val⟫_ℝ ^ 2) / δ) *
      ∏ k ∈ S.erase x, ramp (cross E k η / δ) else 0

theorem continuous_fence (E : Axes N) (S : Finset Site) (δ : ℝ) : Continuous (fence E S δ) :=
  continuous_finsetProd _ fun k _ =>
    contDiff_ramp.continuous.comp ((continuous_cross E k).div_const δ)

theorem continuous_fenceSlope (E : Axes N) (S : Finset Site) (δ : ℝ) (x : Site) :
    Continuous (fenceSlope E S δ x) := by
  unfold fenceSlope
  split_ifs
  · exact ((continuous_deriv_ramp.comp ((continuous_cross E x).div_const δ)).mul
      ((((Span.continuous_coordinate E.p x).pow 2).sub
        ((Span.continuous_coordinate E.q x).pow 2)).div_const δ)).mul
          (continuous_finsetProd _ fun k _ =>
            contDiff_ramp.continuous.comp ((continuous_cross E k).div_const δ))
  · exact continuous_const

theorem hasDerivAt_fence (E : Axes N) (S : Finset Site) (δ : ℝ) (x : Site)
    (η : SpinConfiguration N) :
    HasDerivAt (fun θ => fence E S δ (swirlAt E x θ η)) (fenceSlope E S δ x η) 0 := by
  have h0 : swirlAt E x 0 η = η := Local.swirlAt_zero E x η
  by_cases hx : x ∈ S
  · have e : (fun θ => fence E S δ (swirlAt E x θ η)) = fun θ =>
        ramp (cross E x (swirlAt E x θ η) / δ) * ∏ k ∈ S.erase x, ramp (cross E k η / δ) := by
      funext θ
      rw [fence, ← Finset.mul_prod_erase S _ hx]
      refine congrArg _ (Finset.prod_congr rfl fun k hk => ?_)
      rw [cross_swirl_ne (Finset.ne_of_mem_erase hk)]
    rw [e, fenceSlope, ite_eq_left hx]
    have h1 := (contDiff_ramp.differentiable one_ne_zero (cross E x η / δ)).hasDerivAt
    have h2 := (hasDerivAt_cross E x η).div_const δ
    refine (HasDerivAt.comp (0:ℝ) (h₂ := ramp) ?_ h2).mul_const _
    rwa [h0]
  · have e : (fun θ => fence E S δ (swirlAt E x θ η)) = fun _ => fence E S δ η := by
      funext θ
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [cross_swirl_ne fun h : k = x => hx (h ▸ hk)]
    rw [e, fenceSlope, ite_eq_right hx]
    exact hasDerivAt_const _ _

theorem fence_mem (E : Axes N) (S : Finset Site) (δ : ℝ) (η : SpinConfiguration N) :
    fence E S δ η ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (ramp_mem _).1,
    Finset.prod_le_one₀ (fun _ _ => (ramp_mem _).1) fun _ _ => (ramp_mem _).2⟩

/-- Near the ends of a quadrant the cutoff vanishes. -/
theorem fence_zero (hk : k ∈ S) (h : cross E k η < δ) (hδ : 0 < δ) (x : Site) :
    fence E S δ η = 0 ∧ fenceSlope E S δ x η = 0 := by
  have h1 := ramp_zero ((div_lt_one hδ).mpr h)
  refine ⟨Finset.prod_eq_zero hk h1.1, ?_⟩
  rw [fenceSlope]
  split_ifs
  · by_cases hx : k = x
    · subst hx
      rw [h1.2, zero_mul, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hx, hk⟩) h1.1, mul_zero]
  · rfl

/-- At inner angles a thin cutoff equals one. -/
theorem fence_one (hδ : 0 < δ) (h : ∀ k ∈ S, 2 * δ < cross E k η) (x : Site) :
    fence E S δ η = 1 ∧ fenceSlope E S δ x η = 0 := by
  have h1 (k) (hk : k ∈ S) := ramp_one ((lt_div_iff₀ hδ).mpr (h k hk))
  refine ⟨Finset.prod_eq_one fun k hk => (h1 k hk).1, ?_⟩
  rw [fenceSlope]
  split_ifs with hx
  · rw [(h1 x hx).2, zero_mul, zero_mul]
  · rfl

theorem cross_eq_sway (h : η ∈ covered E) (k : Site) : cross E k η = sway E k η := by
  rw [cross, sway, amplitude, amplitude, abs_of_nonneg (h k).1, abs_of_nonneg (h k).2]

/-- With both amplitudes the derivative is bounded uniformly in the width. -/
theorem exists_fence_bound (E : Axes N) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Finset Site) (δ : ℝ), 0 < δ →
    ∀ x, ∀ η ∈ covered E, |sway E x η * fenceSlope E S δ x η| ≤ M := by
  obtain ⟨M, hM, h⟩ := exists_ramp_bound
  refine ⟨M, hM, fun S δ hδ x η hη => ?_⟩
  rw [← cross_eq_sway hη, fenceSlope]
  split_ifs
  · let w := cross E x η
    have hw : 0 ≤ w / δ := div_nonneg (mul_nonneg (hη x).1 (hη x).2) hδ.le
    let P := ∏ k ∈ S.erase x, ramp (cross E k η / δ)
    have hP : P ∈ Set.Icc (0:ℝ) 1 := ⟨Finset.prod_nonneg fun _ _ => (ramp_mem _).1,
      Finset.prod_le_one₀ (fun _ _ => (ramp_mem _).1) fun _ _ => (ramp_mem _).2⟩
    let d := ⟪E.p, (η x).val⟫_ℝ ^ 2 - ⟪E.q, (η x).val⟫_ℝ ^ 2
    have hd : |d| ≤ 1 := by
      have h1 := Span.amplitude_mem_p E η x
      have h2 := Span.amplitude_mem_q E η x
      rw [amplitude, abs_of_nonneg (hη x).1] at h1
      rw [amplitude, abs_of_nonneg (hη x).2] at h2
      have h3 := pow_le_one₀ (n := 2) h1.1 h1.2
      have h4 := pow_le_one₀ (n := 2) h2.1 h2.2
      rw [abs_le]
      constructor <;> linarith [sq_nonneg ⟪E.p, (η x).val⟫_ℝ, sq_nonneg ⟪E.q, (η x).val⟫_ℝ]
    have e : w * (deriv ramp (w / δ) * (d / δ) * P) = w / δ * deriv ramp (w / δ) * (d * P) := by ring
    change |w * (deriv ramp (w / δ) * (d / δ) * P)| ≤ M
    rw [e, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (h _ hw)
    rw [abs_mul, abs_of_nonneg hP.1]
    exact (mul_le_of_le_one_left hP.1 hd).trans hP.2
  · rw [mul_zero, abs_zero]
    exact hM

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
