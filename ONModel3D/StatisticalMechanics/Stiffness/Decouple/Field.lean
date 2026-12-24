module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Source
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Identity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The total change of the kernel pairing over all sites of a macroscopic box.
The predictions of a smeared transverse spin from single spins are small on
average, so the sum over a box of volume R ^ 3 is at most of order R ^ 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory Function
open Color
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Source)
open Frozen (IsSelectedState)
open PhaseDiagram (Pressure.box_card)
open QuantumFieldTheory.SpinField.Critical (contactWeight contactWeight_nonneg contactWeight_sum)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {e u f : Spin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {P Q : Finset Site} {a b : Site → ℝ} {L M R : ℕ}

theorem integral_component (hν : IsPhase β ν) (hf : ⟪f.val, magnetization ν⟫_ℝ = 0) (x : Site) :
    ∫ σ, component f x σ ∂ν.toMeasure = 0 := by
  have h := integral_inner (𝕜 := ℝ) ((Ward.continuous_site (N := N) x).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)) f.val
  rw [Ward.mean_site hν.stationary x, hf] at h
  exact h

theorem integral_smear (hν : IsPhase β ν) (hf : ⟪f.val, magnetization ν⟫_ℝ = 0) (P : Finset Site)
    (a : Site → ℝ) : ∫ σ, smear f P a σ ∂ν.toMeasure = 0 := by
  simp only [smear_apply]
  rw [integral_finsetSum P fun x _ => ((component f x).continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul _]
  simp only [integral_const_mul, integral_component hν hf, mul_zero, Finset.sum_const_zero]

theorem abs_component_mul_le (hβ : 0 < β) (hν : IsPhase β ν)
    (hf : ⟪f.val, magnetization ν⟫_ℝ = 0) (x y : Site) :
    |∫ σ, component f x σ * component f y σ ∂ν.toMeasure| ≤ 375 * contactWeight (x - y) := by
  let A : C(Spin N, ℝ) := ⟨fun s => ⟪f.val, s.val⟫_ℝ, continuous_const.inner continuous_subtypeVal⟩
  have h := abs_site_covariance_le hβ hν A A x y
  have h0 (z : Site) : ∫ σ, A (σ z) ∂ν.toMeasure = 0 := integral_component hν hf z
  have h1 : ProbabilityTheory.covariance (fun σ => A (σ x)) (fun σ => A (σ y)) ν.toMeasure =
      ∫ σ, component f x σ * component f y σ ∂ν.toMeasure := by
    rw [ProbabilityTheory.covariance]
    simp only [h0, sub_zero]
    rfl
  have h2 (z : Site) : level ν A z ≤ 1 := by
    have hA (s : Spin N) : A s ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      refine (abs_real_inner_le_norm f.val s.val).trans_eq ?_
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]
    have h := integral_mono (μ := ν.toMeasure)
      (((A.continuous.comp (continuous_apply z)).pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (integrable_const (1:ℝ)) fun σ : SpinConfiguration N => hA (σ z)
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  rw [h1] at h
  refine h.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) (contactWeight_nonneg _)) ?_)
  exact Real.sqrt_le_one.mpr ((mul_le_of_le_one_right (level_nonneg _ _ _) (h2 y)).trans (h2 x))

/-- The mean square of a smeared component. -/
theorem integral_smear_sq_le (hβ : 0 < β) (hν : IsPhase β ν)
    (hf : ⟪f.val, magnetization ν⟫_ℝ = 0) (ha : Source L R P a) (hR : 1 ≤ R) :
    ∫ σ, smear f P a σ ^ 2 ∂ν.toMeasure ≤ 9750 * (2 * L + 1) ^ 5 * (R:ℝ) ^ 5 := by
  have hi (x y : Site) : Integrable (fun σ => a x * a y * (component f x σ * component f y σ))
      ν.toMeasure := ((component f x * component f y).continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul _
  have e1 : (fun σ => smear f P a σ ^ 2) =
      fun σ => ∑ x ∈ P, ∑ y ∈ P, a x * a y * (component f x σ * component f y σ) := by
    funext σ
    rw [sq, smear_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hw (x y : Site) : 0 ≤ 375 * contactWeight (x - y) :=
    mul_nonneg (by norm_num) (contactWeight_nonneg _)
  have h1 : ∫ σ, smear f P a σ ^ 2 ∂ν.toMeasure ≤
      ∑ x ∈ P, ∑ y ∈ P, 375 * contactWeight (x - y) := by
    rw [e1, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [integral_const_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_component_mul_le hβ hν hf x y)
    exact (mul_le_of_le_one_right (abs_nonneg _) (ha.bound y)).trans (ha.bound x)
  have h2 : ∑ x ∈ P, ∑ y ∈ P, 375 * contactWeight (x - y) ≤
      ∑ x ∈ box (L * R), ∑ y ∈ box (L * R), 375 * contactWeight (x - y) :=
    (Finset.sum_le_sum_of_subset_of_nonneg ha.inside fun x _ _ =>
      Finset.sum_nonneg fun y _ => hw x y).trans (Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum_of_subset_of_nonneg ha.inside fun y _ _ => hw x y)
  refine h1.trans (h2.trans ?_)
  simp only [← Finset.mul_sum]
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h3 : (2 * ((L * R : ℕ) : ℝ) + 1) ≤ (2 * L + 1) * R := by
    push_cast
    linarith
  calc _ ≤ 375 * (26 * (2 * ((L * R : ℕ) : ℝ) + 1) ^ 5) :=
        mul_le_mul_of_nonneg_left (contactWeight_sum _) (by norm_num)
    _ ≤ 375 * (26 * ((2 * L + 1) * R) ^ 5) := by gcongr
    _ = _ := by ring

/-- The sum over a box of the mean squares of the predictions of a source. -/
theorem sum_shadow_smear_le (hβ : 0 < β) (hν : IsPhase β ν)
    (hf : ⟪f.val, magnetization ν⟫_ℝ = 0) (ha : Source L R P a) (hR : 1 ≤ R) (M : ℕ) :
    ∑ x ∈ box (M * R), ∫ s, shadow β ν x (smear f P a) s ^ 2 ∂sphereLaw N ≤
      9750 ^ 2 * Real.exp (12 * |β|) * (2 * M + 1) ^ 2 * (2 * L + 1) ^ 5 * (R:ℝ) ^ 7 := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h3 : (2 * ((M * R : ℕ) : ℝ) + 1) ≤ (2 * M + 1) * R := by
    push_cast
    linarith
  refine (sum_shadow_sq_le hβ hν _ (integral_smear hν hf P a) (M * R)).trans ?_
  calc _ ≤ 9750 * Real.exp (12 * |β|) * ((2 * M + 1) * R) ^ 2 *
        (9750 * (2 * L + 1) ^ 5 * (R:ℝ) ^ 5) := by
        refine mul_le_mul ?_ (integral_smear_sq_le hβ hν hf ha hR)
          (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        gcongr
    _ = _ := by ring

theorem card_box_le (hR : 1 ≤ R) (M : ℕ) :
    ((box (M * R)).card : ℝ) ≤ (2 * M + 1) ^ 3 * (R:ℝ) ^ 3 := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h3 : (2 * ((M * R : ℕ) : ℝ) + 1) ≤ (2 * M + 1) * R := by
    push_cast
    linarith
  rw [Pressure.box_card]
  push_cast at h3 ⊢
  calc _ ≤ ((2 * (M:ℝ) + 1) * R) ^ 3 := by gcongr
    _ = _ := by ring

/-- The total change of the pairing of two nonnegative sources over a box. -/
theorem sum_couple_change_le (hβ : 0 < β) (hν : IsPhase β ν) (hs : IsSelectedState β e 0 ν)
    (hN : 2 ≤ N.val) (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (hf : ⟪e.val, f.val⟫_ℝ = 0)
    (ha : Source L R P a) (hb : Source L R Q b) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hR : 1 ≤ R) (M : ℕ) {V : ℝ}
    (hV : ∫ σ, (couple β u P Q a b σ / (R:ℝ) ^ 5) ^ 2 ∂ν.toMeasure ≤ V) :
    ∑ x ∈ box (M * R), ∫ p, |couple β u P Q a b (update p.2 x p.1) / (R:ℝ) ^ 5 -
        couple β u P Q a b p.2 / (R:ℝ) ^ 5| ∂renewal β x ν ≤
      (4 * (9750 ^ 2 * Real.exp (12 * |β|) ^ 2 * (2 * M + 1) ^ 2 * (2 * L + 1) ^ 5) +
        2 * √(12 * V * (2 * M + 1) ^ 3)) * (R:ℝ) ^ 2 := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  let c := Real.exp (12 * |β|)
  let T := (R:ℝ) ^ 5
  have hR0 : 0 < T := by positivity
  let Ψ (σ : SpinConfiguration N) := couple β u P Q a b σ / T
  let A (w : Spin N) := |⟪u.val, w.val⟫_ℝ|
  let D (x : Site) := |∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure|
  let G (a : Site → ℝ) (P : Finset Site) (x : Site) :=
    ∫ s, shadow β ν x (smear f P a) s ^ 2 ∂sphereLaw N
  let K := 9750 ^ 2 * c * (2 * (M:ℝ) + 1) ^ 2 * (2 * L + 1) ^ 5
  have hK : 0 ≤ K := by positivity
  have hf' : ⟪f.val, magnetization ν⟫_ℝ = 0 := by
    rw [hs.mean rfl, real_inner_smul_right, real_inner_comm, hf, mul_zero]
  have hp := (PhaseDiagram.maximal_phase hβ hν.stationary hν.gibbs hν.length).1
  have hV0 : 0 ≤ V := (integral_nonneg fun _ => sq_nonneg _).trans hV
  have hG (a : Site → ℝ) (P : Finset Site) (x : Site) : 0 ≤ G a P x :=
    integral_nonneg fun _ => sq_nonneg _
  have hA : Measurable A :=
    (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).abs.measurable
  have h1 (x : Site) : ∫ p, |Ψ (update p.2 x p.1) - Ψ p.2| ∂renewal β x ν ≤
      4 * c * (√(G a P x) * √(G b Q x)) / T + 2 * D x := by
    have h := div_le_div_of_nonneg_right
      (integral_couple_change_le hN hs hβ hp hu hf P Q ha0 hb0 x) hR0.le
    have e1 : ∫ p, |Ψ (update p.2 x p.1) - Ψ p.2| ∂renewal β x ν =
        (∫ p, |couple β u P Q a b (update p.2 x p.1) - couple β u P Q a b p.2|
          ∂renewal β x ν) / T := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Ψ, ← sub_div]
      rw [abs_div, abs_of_pos hR0]
    have e2 : D x = |∫ σ, couple β u P Q a b σ * lean β x A σ ∂ν.toMeasure| / T := by
      simp only [D]
      rw [← abs_of_pos hR0, ← abs_div, ← integral_div]
      refine congrArg _ (integral_congr_ae (Eventually.of_forall fun σ => ?_))
      simp only [Ψ]
      ring
    rw [e1, e2]
    refine h.trans_eq ?_
    simp only [c, G, A]
    ring
  have h2 : ∑ x ∈ box (M * R), √(G a P x) * √(G b Q x) ≤ K * (R:ℝ) ^ 7 := by
    refine (Real.sum_sqrt_mul_sqrt_le _ (hG a P) (hG b Q)).trans ?_
    refine (mul_le_mul (Real.sqrt_le_sqrt (sum_shadow_smear_le hβ hν hf' ha hR M))
      (Real.sqrt_le_sqrt (sum_shadow_smear_le hβ hν hf' hb hR M)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq ?_
    exact Real.mul_self_sqrt (by positivity)
  have h3 : ∑ x ∈ box (M * R), D x ≤ √(12 * V * (2 * M + 1) ^ 3) * (R:ℝ) ^ 2 := by
    have hΨ : Measurable Ψ := (measurable_couple hβ.le u P Q a b).div_const _
    have hB (σ : SpinConfiguration N) : |Ψ σ| ≤ (∑ x ∈ P, ∑ y ∈ Q, |a x * b y|) / T := by
      simp only [Ψ]
      rw [abs_div, abs_of_pos hR0]
      exact div_le_div_of_nonneg_right (abs_couple_le hβ.le u P Q a b σ) hR0.le
    have h := sum_abs_lean_le hν.gibbs hA hΨ hB (box (M * R))
    refine (Real.le_sqrt_of_sq_le (h.trans (mul_le_mul hV (mul_le_mul_of_nonneg_left
      (card_box_le hR M) (by norm_num)) (by positivity) hV0))).trans ?_
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (R:ℝ) ^ 2), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h4 : (R:ℝ) ^ 3 ≤ ((R:ℝ) ^ 2) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hR' (by norm_num)
    calc V * (12 * ((2 * (M:ℝ) + 1) ^ 3 * (R:ℝ) ^ 3)) =
          12 * V * (2 * M + 1) ^ 3 * (R:ℝ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
  have h5 : 4 * c * (∑ x ∈ box (M * R), √(G a P x) * √(G b Q x)) / T ≤ 4 * c * K * (R:ℝ) ^ 2 := by
    rw [div_le_iff₀ hR0]
    calc _ ≤ 4 * c * (K * (R:ℝ) ^ 7) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by simp only [T]; ring
  refine (add_le_add h5 (mul_le_mul_of_nonneg_left h3 (by norm_num))).trans_eq ?_
  simp only [K]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
