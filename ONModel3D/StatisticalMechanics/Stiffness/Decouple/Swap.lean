module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Law
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Recoil
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Gradient
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Positive
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two integrations by parts at one site. Against a function of the
environment without the spin at this site, the velocity times the quadrant
derivative of a conditional mean differs from the derivative under the actual
rotation by the conditional covariances with the oriented products,
continuity/scalar-variance/physical.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open Color
open Mark (Axes)
open Directional (adjacent)
open Walk (speed swirlAt_add)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {x : Site}
  {S : Finset Site} {G H Φ : SpinConfiguration N → ℝ} {D V : Site → SpinConfiguration N → ℝ}
  {A B : ℝ}

/-- A bounded function of the environment which does not read the spin at x. -/
structure IsBlind (E : Axes N) (x : Site) (Φ : SpinConfiguration N → ℝ) (B : ℝ) : Prop where
  measurable : Measurable Φ
  bound : ∀ σ, |Φ σ| ≤ B
  environment : ∀ σ, Φ (cover E σ) = Φ σ
  turn : ∀ t σ, Φ (swirlAt E x t σ) = Φ σ

/-- Integration by parts under the actual rotation. -/
theorem integral_actual (hg : IsGibbsState β ν) (hH : HasRotation E H V) (hΦ : IsBlind E x Φ B) :
    ∫ σ, V x σ * Φ σ ∂ν.toMeasure = -∫ σ, H σ * recoil β E x σ * Φ σ ∂ν.toMeasure := by
  obtain ⟨A, hA⟩ := exists_bound hH.continuous
  obtain ⟨C, hC⟩ := exists_bound (hH.continuous_deriv x)
  refine integral_slope hg hH.continuous.measurable hA
    (hH.continuous_deriv x).measurable.aestronglyMeasurable hΦ.measurable hΦ.bound hΦ.turn
      (C := C) (.of_forall fun σ s t => ?_) (.of_forall fun σ => hH.deriv x σ)
  have hc := continuous_turn E x σ
  exact abs_sub_le_of_countable (f := fun t => H (swirlAt E x t σ))
    (f' := fun t => V x (swirlAt E x t σ)) Set.countable_empty (hH.continuous.comp hc)
      (fun t _ => hasDerivAt_turn (hH.deriv x _)) ((hH.continuous_deriv x).comp hc).measurable
        (fun t => hC _) s t

/-- Almost every spin has two coordinates which do not vanish. -/
theorem ae_coordinates (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, ⟪E.p, (σ x).val⟫_ℝ ≠ 0 ∧ ⟪E.q, (σ x).val⟫_ℝ ≠ 0 := by
  filter_upwards [ae_positive hβ hν ha] with σ hσ
  exact ⟨abs_pos.mp (hσ x).1.1, abs_pos.mp (hσ x).2.1⟩

/-- Integration by parts in the quadrant for smooth functions of the environment. -/
theorem integral_smooth (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (hG : IsSmooth E S G D) (hΦ : IsBlind E x Φ B) :
    ∫ σ, speed β E x σ * D x (cover E σ) * Φ σ ∂ν.toMeasure =
      -∫ σ, G (cover E σ) * recoil β E x σ * Φ σ ∂ν.toMeasure := by
  have hd := Cut.disintegrates hβ hν ha
  have h0 := ae_coordinates hβ hν ha x
  have cG := continuous_comp_cover hG.continuous
  have cD := continuous_comp_cover (hG.continuous_deriv x)
  obtain ⟨A, hA⟩ := exists_bound cG
  obtain ⟨C, hC⟩ := exists_bound cD
  have h1 : ∫ σ, side E x σ * D x (cover E σ) * Φ σ ∂ν.toMeasure =
      -∫ σ, G (cover E σ) * recoil β E x σ * Φ σ ∂ν.toMeasure := by
    refine integral_slope hν.gibbs cG.measurable hA
      ((measurable_side E x).mul cD.measurable).aestronglyMeasurable hΦ.measurable hΦ.bound
        hΦ.turn (C := C) ?_ ?_
    · filter_upwards [h0] with σ hσ s t
      exact abs_cover_sub_le hG hC hσ.1 hσ.2 s t
    · filter_upwards [h0] with σ hσ
      exact hasDerivAt_cover hG hσ.1 hσ.2
  rw [← h1]
  have h2 := integral_side (x := x) (K := fun σ => D x (cover E σ) * Φ σ) (B := C * B) hβ.le hd h0
    (cD.measurable.mul hΦ.measurable) (fun σ => by
      rw [abs_mul]
      exact mul_le_mul (hC σ) (hΦ.bound σ) (abs_nonneg _) ((abs_nonneg _).trans (hC σ)))
    (fun σ => by rw [cover_cover, hΦ.environment])
  simpa only [mul_assoc] using h2.symm

/-- A bounded factor against a function of the environment and its approximation. -/
theorem abs_integral_shade_sub_le {v F F' : SpinConfiguration N → ℝ} {C ε : ℝ}
    (hv : Measurable v) (hb : ∀ σ, |v σ| ≤ C) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hF : Integrable F (shade E ν).toMeasure) (hF' : Integrable F' (shade E ν).toMeasure)
    (h : ∫⁻ η, ‖F η - F' η‖ₑ ∂(shade E ν).toMeasure ≤ ENNReal.ofReal ε) :
    |∫ σ, v σ * F (cover E σ) ∂ν.toMeasure - ∫ σ, v σ * F' (cover E σ) ∂ν.toMeasure| ≤ C * ε := by
  have hm := (continuous_cover (N := N) E).measurable.aemeasurable (μ := ν.toMeasure)
  have hc {F : SpinConfiguration N → ℝ} (hF : Integrable F (shade E ν).toMeasure) :
      Integrable (fun σ => F (cover E σ)) ν.toMeasure :=
    (integrable_map_measure hF.aestronglyMeasurable hm).mp hF
  refine (abs_integral_mul_sub_le hv.aestronglyMeasurable hb (hc hF) (hc hF')).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hε ?_) hC)
  refine Eq.trans_le ?_ h
  exact (lintegral_map' (f := fun η => ‖F η - F' η‖ₑ)
    (hF.sub hF').aestronglyMeasurable.eNorm hm).symm

/-- Integration by parts in the quadrant for functions with integrable gradient. -/
theorem integral_quadrant (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (hG : HasGradient E ν G D) (hΦ : IsBlind E x Φ B) :
    ∫ σ, speed β E x σ * D x (cover E σ) * Φ σ ∂ν.toMeasure =
      -∫ σ, G (cover E σ) * recoil β E x σ * Φ σ ∂ν.toMeasure := by
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hB : 0 ≤ B := (abs_nonneg _).trans (hΦ.bound σ₀)
  let v (σ : SpinConfiguration N) := speed β E x σ * Φ σ
  let w (σ : SpinConfiguration N) := recoil β E x σ * Φ σ
  have hv : Measurable v := (Walk.measurable_speed hβ.le E x).mul hΦ.measurable
  have hw : Measurable w := (continuous_recoil β E x).measurable.mul hΦ.measurable
  have hvb (σ) : |v σ| ≤ 1 * B := by
    simp only [v]
    rw [abs_mul]
    exact mul_le_mul (abs_speed_le β E x σ) (hΦ.bound σ) (abs_nonneg _) zero_le_one
  have hwb (σ) : |w σ| ≤ 12 * |β| * B := by
    simp only [w]
    rw [abs_mul]
    exact mul_le_mul (abs_recoil_le β E x σ) (hΦ.bound σ) (abs_nonneg _) (by positivity)
  let C := 1 * B + 12 * |β| * B
  have hC : 0 ≤ C := by positivity
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  let δ := ε / (C + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨S, G', D', hS, h1, h2⟩ := hG.approximate (.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have h3 := abs_integral_shade_sub_le hv hvb (by positivity) hδ.le (hG.integrable.2 x)
    (integrable_covered ν (hS.continuous_deriv x)) ((le_tsum _ x).trans h2)
  have h4 := abs_integral_shade_sub_le hw hwb (by positivity) hδ.le hG.integrable.1
    (integrable_covered ν hS.continuous) h1
  have h5 := integral_smooth hβ hν ha hS hΦ
  have e1 (D : Site → SpinConfiguration N → ℝ) :
      ∫ σ, speed β E x σ * D x (cover E σ) * Φ σ ∂ν.toMeasure =
        ∫ σ, v σ * D x (cover E σ) ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => by simp only [v]; ring)
  have e2 (G : SpinConfiguration N → ℝ) :
      ∫ σ, G (cover E σ) * recoil β E x σ * Φ σ ∂ν.toMeasure =
        ∫ σ, w σ * G (cover E σ) ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => by simp only [w]; ring)
  rw [e1, e2] at h5 ⊢
  have h6 : C * δ ≤ ε := by
    have h7 : C * δ = C / (C + 1) * ε := by simp only [δ]; field_simp
    rw [h7]
    exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).mpr (by linarith))
  have h8 := abs_add_le (∫ σ, v σ * D x (cover E σ) ∂ν.toMeasure -
    ∫ σ, v σ * D' x (cover E σ) ∂ν.toMeasure) (∫ σ, w σ * G (cover E σ) ∂ν.toMeasure -
      ∫ σ, w σ * G' (cover E σ) ∂ν.toMeasure)
  have h9 : 1 * B * δ + 12 * |β| * B * δ = C * δ := by simp only [C]; ring
  rw [show ∫ σ, v σ * D x (cover E σ) ∂ν.toMeasure + ∫ σ, w σ * G (cover E σ) ∂ν.toMeasure =
    (∫ σ, v σ * D x (cover E σ) ∂ν.toMeasure - ∫ σ, v σ * D' x (cover E σ) ∂ν.toMeasure) +
      (∫ σ, w σ * G (cover E σ) ∂ν.toMeasure - ∫ σ, w σ * G' (cover E σ) ∂ν.toMeasure) by
    rw [h5]; ring]
  linarith

/-- The difference of the two derivatives against a blind function. -/
theorem integral_difference (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (hH : HasRotation E H V) (hD : HasGradient E ν (quench β 0 E H) D) (hΦ : IsBlind E x Φ B) :
    ∫ σ, speed β E x σ * D x (cover E σ) * Φ σ ∂ν.toMeasure - ∫ σ, V x σ * Φ σ ∂ν.toMeasure =
      β * ∑ y ∈ adjacent x, ∫ σ, shared β E H (twirl E x y) σ * Φ σ ∂ν.toMeasure := by
  have hd := Cut.disintegrates hβ hν ha
  obtain ⟨A, hA⟩ := exists_bound hH.continuous
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA σ₀)
  let q := quench β 0 E H
  have hq : Measurable q := measurable_quench hβ.le 0 E hH.continuous
  have hqA : ∀ σ, |q σ| ≤ A := abs_quench_le β 0 E hA
  have hqΦ (σ) : |q σ * Φ σ| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (hqA σ) (hΦ.bound σ) (abs_nonneg _) hA0
  have cT (y : Site) : Continuous (twirl E x y) := continuous_twirl E x y
  have cHT (y : Site) : Continuous fun σ => H σ * twirl E x y σ := hH.continuous.mul (cT y)
  have bHT (y : Site) (σ) : |H σ * twirl E x y σ| ≤ A * 2 := by
    rw [abs_mul]
    exact mul_le_mul (hA σ) (abs_twirl_le E x y σ) (abs_nonneg _) hA0
  -- The mean of a function against the sum of the oriented products.
  have hsum {K : SpinConfiguration N → ℝ} (hK : Measurable K) (hKA : ∀ σ, |K σ| ≤ A) :
      ∫ σ, K σ * recoil β E x σ * Φ σ ∂ν.toMeasure =
        β * ∑ y ∈ adjacent x, ∫ σ, K σ * twirl E x y σ * Φ σ ∂ν.toMeasure := by
    rw [← integral_finsetSum, ← integral_const_mul]
    · refine integral_congr_ae (.of_forall fun σ => ?_)
      simp only [recoil]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    · refine fun y _ => Integrable.of_bound
        ((hK.mul (cT y).measurable).mul hΦ.measurable).aestronglyMeasurable (A * 2 * B)
          (.of_forall fun σ => ?_)
      change |K σ * twirl E x y σ * Φ σ| ≤ _
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hKA σ) (abs_twirl_le E x y σ) (abs_nonneg _) hA0) (hΦ.bound σ)
        (abs_nonneg _) (by positivity)
  rw [integral_quadrant hβ hν ha hD hΦ, integral_actual hν.gibbs hH hΦ]
  simp only [quench_cover]
  rw [hsum hq hqA, hsum hH.continuous.measurable hA, ← mul_neg, ← mul_neg, ← mul_sub,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  have h1 := integral_mul_env hβ.le hd (cHT y).measurable (bHT y) hΦ.measurable hΦ.bound
    hΦ.environment
  have h2 := integral_mul_env (K := fun σ => q σ * Φ σ) hβ.le hd (cT y).measurable
    (abs_twirl_le E x y) (hq.mul hΦ.measurable) hqΦ (fun σ => by
      simp only [q, quench_cover, hΦ.environment])
  have hqT : Measurable (quench β 0 E (twirl E x y)) := measurable_quench hβ.le 0 E (cT y)
  have i1 : Integrable (fun σ => quench β 0 E (fun σ => H σ * twirl E x y σ) σ * Φ σ)
      ν.toMeasure := by
    refine Integrable.of_bound ((measurable_quench hβ.le 0 E (cHT y)).mul
      hΦ.measurable).aestronglyMeasurable (A * 2 * B) (.of_forall fun σ => ?_)
    change |quench β 0 E (fun σ => H σ * twirl E x y σ) σ * Φ σ| ≤ _
    rw [abs_mul]
    exact mul_le_mul (abs_quench_le β 0 E (bHT y) σ) (hΦ.bound σ) (abs_nonneg _) (by positivity)
  have i2 : Integrable (fun σ => quench β 0 E (twirl E x y) σ * (q σ * Φ σ)) ν.toMeasure := by
    refine Integrable.of_bound (hqT.mul (hq.mul hΦ.measurable)).aestronglyMeasurable (2 * (A * B))
      (.of_forall fun σ => ?_)
    change |quench β 0 E (twirl E x y) σ * (q σ * Φ σ)| ≤ _
    rw [abs_mul]
    exact mul_le_mul (abs_quench_le β 0 E (abs_twirl_le E x y) σ) (hqΦ σ) (abs_nonneg _) zero_le_two
  have e1 : ∫ σ, q σ * twirl E x y σ * Φ σ ∂ν.toMeasure =
      ∫ σ, twirl E x y σ * (q σ * Φ σ) ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => by ring)
  change -∫ σ, q σ * twirl E x y σ * Φ σ ∂ν.toMeasure - -∫ σ, H σ * twirl E x y σ * Φ σ ∂ν.toMeasure = _
  rw [e1, h1, h2, neg_sub_neg, ← integral_sub i1 i2]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [shared, q]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
