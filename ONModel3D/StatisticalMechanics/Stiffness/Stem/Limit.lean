module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Average
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Insertion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Limits of averages over growing boxes. The translates of a box differ from
the box by a small fraction, so the limits are translation invariant. The cost
of the law vanishes against the volume, so the resampling residuals have mean
zero and the limits are Gibbs states, continuity/stem.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (window residual)
open scoped ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν ρ : ProbabilityMeasure (SpinConfiguration N)}
  {P : ℕ → ProbabilityMeasure (SpinConfiguration N)} {c : ℕ → Site} {R : ℕ → ℕ} {K : ℕ → ℝ}

theorem ball_mono (c : Site) {r R : ℕ} (h : r ≤ R) : move c (box r) ⊆ move c (box R) := by
  refine Finset.map_subset_map.mpr fun x hx => ?_
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  exact fun i => ⟨by have := (hx i).1; omega, by have := (hx i).2; omega⟩

/-- A sum over a box and over a translate of the box. -/
theorem abs_sum_translate_le (Φ : Site → ℝ) {M : ℝ} (hΦ : ∀ z, |Φ z| ≤ M) (c v : Site)
    {m : ℕ} (hv : v ∈ box m) (R : ℕ) :
    |∑ z ∈ move c (box R), Φ (z + v) - ∑ z ∈ move c (box R), Φ z| ≤
      2 * M * ((2 * (R + m : ℕ) + 1 : ℝ) ^ 3 - (2 * R + 1) ^ 3) := by
  classical
  let B := move c (box (R + m))
  let Q := move c (box R)
  have hQ : Q ⊆ B := ball_mono c (Nat.le_add_right R m)
  let Q' := Q.image (· + v)
  have hinj : Function.Injective fun z : Site => z + v := add_left_injective v
  have hQ' : Q' ⊆ B := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    change c + w + v ∈ move c (box (R + m))
    rw [add_assoc, mem_move]
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hw hv ⊢
    intro i
    have h1 := hw i
    have h2 := hv i
    rw [Pi.add_apply]
    push_cast
    constructor <;> omega
  have key (A : Finset Site) (hA : A ⊆ B) (hc : A.card = Q.card) :
      |∑ z ∈ B, Φ z - ∑ z ∈ A, Φ z| ≤ M * ((2 * (R + m : ℕ) + 1 : ℝ) ^ 3 - (2 * R + 1) ^ 3) := by
    rw [← Finset.sum_sdiff hA, add_sub_cancel_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ M fun z _ => hΦ z).trans_eq ?_)
    have h1 : ((B \ A).card : ℝ) + A.card = B.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hA
    rw [hc, ball_card, ball_card] at h1
    push_cast at h1
    rw [nsmul_eq_mul]
    push_cast
    linear_combination M * h1
  have h1 := key Q' hQ' (Finset.card_image_of_injective _ hinj)
  have h2 := key Q hQ rfl
  rw [Finset.sum_image fun _ _ _ _ h => hinj h, abs_sub_comm] at h1
  have h3 := abs_sub_le (∑ z ∈ Q, Φ (z + v)) (∑ z ∈ B, Φ z) (∑ z ∈ Q, Φ z)
  linarith only [h1, h2, h3]

theorem tendsto_boundary (hR : Tendsto R atTop atTop) (m : ℕ) :
    Tendsto (fun j => ((2 * (R j + m : ℕ) + 1 : ℝ) ^ 3 - (2 * R j + 1) ^ 3) /
      (2 * R j + 1) ^ 3) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => (2 * (R j : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_natCast_atTop_atTop.comp hR).const_mul_atTop two_pos)
  have h2 : Tendsto (fun j => 1 + 2 * (m:ℝ) * (2 * (R j : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (h1.inv_tendsto_atTop.const_mul (2 * (m:ℝ))).const_add 1
  have h3 := (h2.pow 3).sub_const 1
  rw [one_pow, sub_self] at h3
  refine h3.congr fun j => ?_
  have : (0:ℝ) < 2 * R j + 1 := by positivity
  push_cast
  field_simp
  ring

/-- Limits of averages over growing boxes are translation invariant. -/
theorem stationary_of_averages (hR : Tendsto R atTop atTop)
    (hρ : Tendsto (fun j => averaged (P j) (c j) (R j)) atTop (𝓝 ρ)) :
    IsTranslationInvariant ρ := by
  rw [translationInvariant_iff]
  intro v
  apply ext_of_observe
  intro S F
  obtain ⟨m, hm⟩ := (eventually_subset_box {v}).exists
  have hv : v ∈ box m := hm (Finset.mem_singleton_self v)
  let G := observe F
  let G' : C(SpinConfiguration N, ℝ) := G.comp ⟨_, continuous_shift v⟩
  rw [integral_translate v ρ G.continuous]
  have h1 := ((ProbabilityMeasure.continuous_integral_continuousMap G').tendsto ρ).comp hρ
  have h2 := ((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto ρ).comp hρ
  refine sub_eq_zero.mp (tendsto_nhds_unique (h1.sub h2) ?_)
  have hlim := (tendsto_boundary hR m).const_mul (2 * ‖G‖)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun j => ?_) hlim
  let Φ (z : Site) := ∫ σ, G (shift z σ) ∂(P j).toMeasure
  have hΦ (z : Site) : |Φ z| ≤ ‖G‖ := by
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun σ =>
      G.norm_coe_le_norm (shift z σ))).trans_eq ?_
    rw [probReal_univ, mul_one]
  have h3 := abs_sum_translate_le Φ hΦ (c j) v hv (R j)
  have hcard : ((move (c j) (box (R j))).card : ℝ) = (2 * R j + 1) ^ 3 := by
    rw [ball_card]
    push_cast
    rfl
  have hp : (0:ℝ) < (2 * R j + 1) ^ 3 := by positivity
  change |(∫ σ, G' σ ∂(averaged (P j) (c j) (R j)).toMeasure) -
    ∫ σ, G σ ∂(averaged (P j) (c j) (R j)).toMeasure| ≤ _
  rw [integral_averaged_continuous _ _ _ G'.continuous, integral_averaged_continuous _ _ _
    G.continuous, hcard, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  have h4 (z : Site) : ∫ σ, G' (shift z σ) ∂(P j).toMeasure = Φ (z + v) := by
    refine integral_congr_ae (ae_of_all _ fun σ => congrArg G (funext fun x => ?_))
    exact congrArg σ (add_assoc z v x).symm
  simp only [h4]
  refine (mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hp).le).trans_eq ?_
  ring

/-- Limits of averages of laws with a small cost are Gibbs states. -/
theorem gibbs_of_averages (hν : IsGibbsState β ν)
    (hK : Tendsto (fun j => K j / (2 * R j + 1 : ℝ) ^ 3) atTop (𝓝 0))
    (hP : ∀ j, ∀ G : SpinConfiguration N → ℝ, Continuous G → (∀ σ, 0 ≤ G σ) →
      ∫ σ, G σ ∂(P j).toMeasure ≤ Real.exp (K j) * ∫ σ, G σ ∂ν.toMeasure)
    (hρ : Tendsto (fun j => averaged (P j) (c j) (R j)) atTop (𝓝 ρ)) : IsGibbsState β ρ := by
  rw [isGibbsState_iff]
  intro Λ S F
  let Z := residual β Λ F
  obtain ⟨r, hr⟩ := (eventually_subset_box (window Λ S)).exists
  have key (s : ℝ) : s * ∫ σ, Z σ ∂ρ.toMeasure ≤ 0 := by
    let b := |s| * ‖Z‖
    have hb : 0 ≤ b := by positivity
    let D (σ : SpinConfiguration N) := b + s * Z σ
    have hD : Continuous D := continuous_const.add (continuous_const.mul Z.continuous)
    have hD0 (σ) : 0 ≤ D σ := by
      have h : |s * Z σ| ≤ b := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Z.norm_coe_le_norm σ) (abs_nonneg s)
      change 0 ≤ b + s * Z σ
      linarith only [(abs_le.mp h).1]
    have h1 : ∫ σ, D σ ∂ρ.toMeasure ≤ b := by
      refine Infrared.integral_le_of_log_one_add _ D hD hD0 hb fun t ht => ?_
      have hpos (σ) : 0 < 1 + t * D σ := by have := mul_nonneg ht.le (hD0 σ); linarith only [this]
      let L : C(SpinConfiguration N, ℝ) := ⟨fun σ => Real.log (1 + t * D σ),
        (continuous_const.add (continuous_const.mul hD)).log fun σ => (hpos σ).ne'⟩
      have h2 := ((ProbabilityMeasure.continuous_integral_continuousMap L).tendsto ρ).comp hρ
      have h3 := (hK.const_mul ((2 * r + 1 : ℝ) ^ 3)).add_const (Real.log (1 + t * b))
      rw [mul_zero, zero_add] at h3
      refine le_of_tendsto_of_tendsto' h2 h3 fun j => ?_
      have hb1 : 0 < 1 + t * b := by positivity
      have he (σ) : 1 + t * D σ = (1 + t * b) + t * s * Z σ := by
        simp only [D]
        ring
      have h4 := sum_log_le hν F hr (hP j) hb1 (c := t * s) (fun σ => he σ ▸ hpos σ)
        (move (c j) (box (R j)))
      have hcard : ((move (c j) (box (R j))).card : ℝ) = (2 * R j + 1) ^ 3 := by
        rw [ball_card]
        push_cast
        rfl
      have hp : (0:ℝ) < (2 * R j + 1) ^ 3 := by positivity
      change ∫ σ, L σ ∂(averaged (P j) (c j) (R j)).toMeasure ≤ _
      rw [integral_averaged_continuous _ _ _ L.continuous, hcard]
      rw [hcard] at h4
      have h5 (z) (σ) : L (shift z σ) = Real.log ((1 + t * b) + t * s * Z (shift z σ)) :=
        congrArg Real.log (he _)
      simp only [h5]
      refine (mul_le_mul_of_nonneg_left h4 (inv_pos.mpr hp).le).trans_eq ?_
      field_simp
    have hi := Z.continuous.integrable_of_hasCompactSupport (μ := ρ.toMeasure) (.of_compactSpace _)
    unfold D at h1
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, probReal_univ, one_smul,
      integral_const_mul] at h1
    linarith only [h1]
  have hz : ∫ σ, Z σ ∂ρ.toMeasure = 0 := by linarith only [key 1, key (-1)]
  change ∫ σ, (observe F σ - resample β Λ (observe F) σ) ∂ρ.toMeasure = 0 at hz
  rw [integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))]
    at hz
  exact sub_eq_zero.mp hz

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
