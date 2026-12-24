module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Paint
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Amplitude
public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Boundary
import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Boundary
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small heights along an axis are rare in every Gibbs state of a bounded
homogeneous field. At distinct sites they occur with a product rate, since the
density of a finite pattern is bounded by a power of a constant,
continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}

/-- The density of a finite pattern against the independent uniform spins. -/
theorem expectation_le_reference (hβ : 0 ≤ β) (hH : 0 ≤ H) (e : Spin N) (Λ : Finset Site)
    (σ : SpinConfiguration N) {F : Pattern N Λ → ℝ} (hF : Continuous F) (hp : ∀ η, 0 ≤ F η) :
    fieldExpectation β e H Λ (fun x => (σ x).val) F ≤
      Real.exp (12*β + 2*H) ^ Λ.card * ∫ η, F η ∂reference N Λ := by
  let q (η : Pattern N Λ) := Real.exp (Upper.fieldEnergy e H Λ η) * weight β Λ (fun x => (σ x).val) η
  let K := (6*β + H) * Λ.card
  have hq : Continuous q :=
    (Upper.continuous_fieldEnergy e H Λ).rexp.mul (continuous_weight β Λ _)
  have hi {G : Pattern N Λ → ℝ} (hG : Continuous G) : Integrable G (reference N Λ) :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (η : Pattern N Λ) : q η ∈ Set.Icc (Real.exp (-K)) (Real.exp K) := by
    let s := ∑ d ∈ incidentBonds Λ, ⟪field Λ (fun x => (σ x).val) η d.1,
      field Λ (fun x => (σ x).val) η (d.1 + Pi.single d.2 1)⟫_ℝ
    have hs : |s| ≤ 6 * Λ.card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun d _ =>
        Upper.abs_bond_le (fun x => (norm_eq_of_mem_sphere _).le) Λ η _ _).trans ?_)
      rw [nsmul_eq_mul, mul_one]
      exact_mod_cast XY.Current.Label.card_incident_le Λ
    have hf : |∑ i, ⟪e.val, (η i).val⟫_ℝ| ≤ Λ.card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
        (abs_real_inner_le_norm _ _).trans_eq ?_).trans_eq ?_)
      · rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]
      · rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    have he : q η = Real.exp (H * (∑ i, ⟪e.val, (η i).val⟫_ℝ) + β * s) :=
      (Real.exp_add _ _).symm
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 hβ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hβ
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hf).2 hH
    have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 hH
    exact ⟨Real.exp_le_exp.mpr (by unfold K; linarith only [h2, h4]),
      Real.exp_le_exp.mpr (by unfold K; linarith only [h1, h3])⟩
  have hz : Real.exp (-K) ≤ ∫ η, q η ∂reference N Λ := by
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _) (hi hq) fun η => (hb η).1)
    rw [integral_const, probReal_univ, one_smul]
  have hn : (∫ η, F η * q η ∂reference N Λ) ≤ Real.exp K * ∫ η, F η ∂reference N Λ := by
    rw [← integral_const_mul]
    exact integral_mono (hi (hF.mul hq)) ((hi hF).const_mul _) fun η =>
      (mul_le_mul_of_nonneg_left (hb η).2 (hp η)).trans_eq (mul_comm _ _)
  rw [Upper.fieldExpectation_quotient]
  change (∫ η, F η * q η ∂reference N Λ) / (∫ η, q η ∂reference N Λ) ≤ _
  rw [div_le_iff₀ ((Real.exp_pos _).trans_le hz)]
  have h0 : 0 ≤ ∫ η, F η ∂reference N Λ := integral_nonneg hp
  have hK : Real.exp (12*β + 2*H) ^ Λ.card = Real.exp K * Real.exp K := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    exact congrArg Real.exp (by unfold K; ring)
  refine hn.trans ?_
  rw [hK]
  calc
    _ = Real.exp K * Real.exp K * (∫ η, F η ∂reference N Λ) * Real.exp (-K) := by
      have : Real.exp K * Real.exp (-K) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (-(Real.exp K * ∫ η, F η ∂reference N Λ)) * this
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (mul_nonneg (by positivity) h0)

/-- A continuous cutoff equal to one at small heights. -/
def cutoff (δ : ℝ) (t : ℝ) : ℝ := max 0 (min 1 (2 - |t| / δ))

theorem continuous_cutoff (δ : ℝ) : Continuous (cutoff δ) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const δ)))

theorem cutoff_mem (δ t : ℝ) : cutoff δ t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cutoff_one {δ t : ℝ} (hδ : 0 < δ) (h : |t| < δ) : cutoff δ t = 1 := by
  have : |t| / δ < 1 := (div_lt_one hδ).mpr h
  rw [cutoff, min_eq_left (by linarith only [this]), max_eq_right zero_le_one]

theorem cutoff_zero {δ t : ℝ} (hδ : 0 < δ) (h : 2*δ ≤ |t|) : cutoff δ t = 0 := by
  have : 2 ≤ |t| / δ := (le_div_iff₀ hδ).mpr h
  exact max_eq_left ((min_le_right _ _).trans (by linarith only [this]))

/-- The uniform mass of small heights does not depend on the axis. -/
theorem integral_cutoff (u v : Spin N) (δ : ℝ) :
    (∫ s, cutoff δ (height u s) ∂sphereLaw N) = ∫ s, cutoff δ (height v s) ∂sphereLaw N := by
  obtain ⟨U, rfl⟩ := exists_rotation u v
  rw [← (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding
    fun s => cutoff δ (height (rotatePoint U u) s)]
  refine integral_congr_ae (ae_of_all _ fun s => congrArg (cutoff δ) ?_)
  exact (U.inner_map_map u.val s.val).symm

/-- Small heights have small uniform mass. -/
theorem exists_cutoff (N : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Spin N, (∫ s, cutoff δ (height u s) ∂sphereLaw N) ≤ ε := by
  let v : Spin N := ExternalField.unit ⟨0, N.pos⟩
  have h : Tendsto (fun n : ℕ => ∫ s, cutoff (1/((n:ℝ)+1)) (height v s) ∂sphereLaw N) atTop
      (𝓝 (∫ _, (0:ℝ) ∂sphereLaw N)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((continuous_cutoff _).comp (continuous_height v)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun s => ?_) ?_
    · rw [Real.norm_of_nonneg (cutoff_mem _ _).1]
      exact (cutoff_mem _ _).2
    · filter_upwards [sphere_height_ne v] with s hs
      refine tendsto_const_nhds.congr' ?_
      have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at hl
      filter_upwards [hl.eventually_le_const (abs_pos.mpr hs)] with n hn
      exact (cutoff_zero (by positivity) hn).symm
  rw [integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually_le_const hε).exists
  exact ⟨1/((n:ℝ)+1), by positivity, fun u => (integral_cutoff u v _).trans_le hn⟩

theorem sparse_of_cutoff (hβ : 0 ≤ β) (hH : 0 ≤ H) (hν : IsFieldGibbs β e H ν) (u : Spin N)
    {δ ε : ℝ} (hδ : 0 < δ) (h : (∫ s, cutoff δ (height u s) ∂sphereLaw N) ≤ ε) :
    IsSparse ν.toMeasure (amplitude u) δ (Real.exp (12*β + 2*H) * ε) := by
  intro I
  let G : C(Pattern N I,ℝ) := ⟨fun η => ∏ i, cutoff δ (height u (η i)),
    continuous_finsetProd _ fun i _ => (continuous_cutoff δ).comp
      ((continuous_height u).comp (continuous_apply i))⟩
  have hG (η) : 0 ≤ G η := Finset.prod_nonneg fun i _ => (cutoff_mem _ _).1
  have hm : MeasurableSet {σ : SpinConfiguration N | ∀ x ∈ I, amplitude u σ x < δ} := by
    have he : {σ : SpinConfiguration N | ∀ x ∈ I, amplitude u σ x < δ} =
        ⋂ x ∈ I, {σ | amplitude u σ x < δ} := by ext σ; simp
    rw [he]
    refine Finset.measurableSet_biInter _ fun x _ => measurableSet_lt ?_ measurable_const
    exact ((continuous_height u).comp (continuous_apply x)).abs.measurable
  have h1 : ν.toMeasure.real {σ | ∀ x ∈ I, amplitude u σ x < δ} ≤
      ∫ σ, observe G σ ∂ν.toMeasure := by
    rw [← integral_indicator_one hm]
    refine integral_mono ((integrable_const (1:ℝ)).indicator hm)
      ((observe G).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
    by_cases hσ : σ ∈ {σ : SpinConfiguration N | ∀ x ∈ I, amplitude u σ x < δ}
    · rw [Set.indicator_of_mem hσ]
      refine le_of_eq (Finset.prod_eq_one fun i _ => ?_).symm
      exact cutoff_one hδ (hσ i.val i.property)
    · rw [Set.indicator_of_notMem hσ]
      exact hG _
  refine h1.trans ?_
  have h2 : (∫ η, G η ∂reference N I) = (∫ s, cutoff δ (height u s) ∂sphereLaw N) ^ I.card := by
    have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ↥I => sphereLaw N)
      fun _ s => cutoff δ (height u s)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at this
    exact this
  have h3 (σ : SpinConfiguration N) : fieldResample β e H I (observe G) σ ≤
      (Real.exp (12*β + 2*H) * ε) ^ I.card := by
    have hc : fieldResample β e H I (observe G) σ =
        fieldExpectation β e H I (fun x => (σ x).val) G := by
      refine congrArg (fieldExpectation β e H I fun x => (σ x).val) (funext fun η => ?_)
      refine congrArg G (funext fun i => ?_)
      exact dite_eq_left i.property
    rw [hc]
    refine (expectation_le_reference hβ hH e I σ G.continuous hG).trans ?_
    rw [h2, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun s => (cutoff_mem _ _).1))
      (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) _
  rw [fieldGibbs_iff.mp hν I I G]
  refine (integral_mono ((continuous_fieldResample β e H I
    (observe G)).integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _)
    h3).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- One rate function serves all states, axes and fields up to a given strength. -/
theorem exists_sparse (N : ℕ+) (hβ : 0 ≤ β) (H₀ : ℝ) : ∃ δ : ℝ → ℝ, (∀ ε, 0 < ε → 0 < δ ε) ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)) (e u : Spin N) (H : ℝ), 0 ≤ H → H ≤ H₀ →
      IsFieldGibbs β e H ν → ∀ ε, 0 < ε → IsSparse ν.toMeasure (amplitude u) (δ ε) ε := by
  have h (ε : ℝ) : ∃ δ : ℝ, 0 < ε → 0 < δ ∧ ∀ u : Spin N,
      (∫ s, cutoff δ (height u s) ∂sphereLaw N) ≤ Real.exp (-(12*β + 2*H₀)) * ε := by
    by_cases hε : 0 < ε
    · obtain ⟨δ, hδ⟩ := exists_cutoff N (mul_pos (Real.exp_pos (-(12*β + 2*H₀))) hε)
      exact ⟨δ, fun _ => hδ⟩
    · exact ⟨0, fun h => (hε h).elim⟩
  choose δ hδ using h
  refine ⟨δ, fun ε hε => (hδ ε hε).1, fun ν e u H hH hH' hν ε hε I => ?_⟩
  refine (sparse_of_cutoff hβ hH hν u (hδ ε hε).1 ((hδ ε hε).2 u) I).trans
    (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_of_le_one_left hε.le (Real.exp_le_one_iff.mpr ?_)
  linarith only [hH']

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
