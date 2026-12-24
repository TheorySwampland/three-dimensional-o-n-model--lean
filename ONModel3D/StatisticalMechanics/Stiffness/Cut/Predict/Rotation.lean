module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Predict.Turn
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Predict.Gain
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Shape
import Mathlib.Probability.CondVar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rotation of one spin on the frontier changes the prediction by the
conditional covariances of the reading with the exterior neighbours. Each of
them is bounded by the gain from observing this neighbour,
continuity/plane-stiffness.md, before (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory CenterPlane
open Mark (Axes)
open Color (swirlAt)
open Markov (given)
open Directional (adjacent)
open scoped InnerProductSpace ProbabilityTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {S : Finset Site}
  {F : SpinConfiguration N → ℝ} {x y : Site}

/-- The coordinate `p.2` of the spin at `p.1`. -/
def coord (p : Site × Fin N) (τ : SpinConfiguration N) : ℝ := (τ p.1).val p.2

theorem continuous_coord (p : Site × Fin N) : Continuous (coord p) := by
  unfold coord
  fun_prop

theorem abs_coord_le (p : Site × Fin N) (τ : SpinConfiguration N) : |coord p τ| ≤ 1 :=
  (PiLp.norm_apply_le (τ p.1).val p.2).trans_eq (norm_eq_of_mem_sphere _)

theorem exterior_coord {p : Site × Fin N} (h : p.1 ∉ S) :
    DependsOn (coord p) ((S : Set Site)ᶜ) := fun σ τ he => by
  rw [coord, coord, he p.1 (fun hs => h (Finset.mem_coe.mp hs))]

/-- The conditional covariance of the reading and one coordinate. -/
def drift (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (F : SpinConfiguration N → ℝ) (p : Site × Fin N) (σ : SpinConfiguration N) : ℝ :=
  predict β ν S (fun τ => F τ * coord p τ) σ - predict β ν S F σ * predict β ν S (coord p) σ

/-- The coordinates of the exterior neighbours of `x`. -/
def nearby (S : Finset Site) (x : Site) : Finset (Site × Fin N) :=
  (adjacent x \ S) ×ˢ Finset.univ

theorem mem_nearby {p : Site × Fin N} :
    p ∈ nearby S x ↔ p.1 ∈ adjacent x ∧ p.1 ∉ S := by simp [nearby]

theorem card_nearby_le (S : Finset Site) (x : Site) :
    ((nearby (N := N) S x).card : ℝ) ≤ 6 * N := by
  rw [nearby, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast Nat.mul_le_mul_right _
    ((Finset.card_le_card Finset.sdiff_subset).trans (Directional.card_adjacent x))

theorem tug_eq (S : Finset Site) (x : Site) (v : SpinSpace N) (τ : SpinConfiguration N) :
    tug S x v τ = ∑ p ∈ nearby S x, v p.2 * coord p τ := by
  rw [nearby, Finset.sum_product, tug]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [coord, mul_comm]

theorem tilt_tug (hF : Continuous F) (v : SpinSpace N) (σ : SpinConfiguration N) :
    tilt β ν S (fun τ => F τ * tug S x v τ) σ =
      ∑ p ∈ nearby S x, v p.2 * tilt β ν S (fun τ => F τ * coord p τ) σ := by
  have hi (p : Site × Fin N) :
      Integrable (fun τ => v p.2 * (F τ * coord p τ * crossWeight β S σ τ)) ν.toMeasure :=
    (integrable_crossWeight (hF.mul (continuous_coord p)) β S σ).const_mul _
  simp only [tilt, ← integral_const_mul]
  refine Eq.trans ?_ (integral_finsetSum _ fun p _ => hi p)
  refine integral_congr_ae (.of_forall fun τ => ?_)
  simp only [tug_eq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The derivative of the prediction under the rotation at a site of `S`. -/
theorem hasDerivAt_predict (hF : Continuous F) (E : Axes N) (hx : x ∈ S)
    (σ : SpinConfiguration N) :
    HasDerivAt (fun t => predict β ν S F (swirlAt E x t σ))
      (β * ∑ p ∈ nearby S x, spinRate E (σ x).val p.2 * drift β ν S F p σ) 0 := by
  have hz := (tilt_one_pos β ν S σ).ne'
  have h1 := hasDerivAt_tilt (β := β) (ν := ν) hF E hx σ
  have h2 := hasDerivAt_tilt (β := β) (ν := ν) (F := fun _ => 1) continuous_const E hx σ
  have h := h1.fun_div h2 (by rwa [Local.swirlAt_zero])
  refine h.congr_deriv ?_
  rw [Local.swirlAt_zero, tilt_tug hF, tilt_tug continuous_const]
  simp only [one_mul]
  set Z := tilt β ν S (fun _ => 1) σ
  have e (A A' B : ℝ) : (β * A' * Z - A * (β * B)) / Z ^ 2 =
      β * (A' / Z - A / Z * (B / Z)) := by field_simp
  rw [e, Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p _ => ?_)
  rw [drift, predict, predict, predict]
  ring

/-- Conditional means contract the square norm. -/
theorem integral_condExp_sq_le {X : SpinConfiguration N → ℝ} (hX : MemLp X 2 ν.toMeasure)
    (U : Set Site) : ∫ σ, given ν U X σ ^ 2 ∂ν.toMeasure ≤ ∫ σ, X σ ^ 2 ∂ν.toMeasure := by
  have hm := observed_le N U
  have hv : 0 ≤ᵐ[ν.toMeasure] Var[X; ν.toMeasure | observed N U] :=
    condExp_nonneg (ae_of_all _ fun σ => sq_nonneg _)
  have h1 : ∫ σ, (ν.toMeasure[X ^ 2 | observed N U]) σ ∂ν.toMeasure = ∫ σ, X σ ^ 2 ∂ν.toMeasure :=
    integral_condExp hm
  rw [← h1]
  refine integral_mono_ae (hX.condExp one_le_two).integrable_sq integrable_condExp ?_
  filter_upwards [hv, ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp hm hX] with σ h2 h3
  rw [h3] at h2
  exact sub_nonneg.mp h2

/-- The covariance with a neighbour is at most the gain from observing it. -/
theorem integral_drift_sq_le (hg : IsGibbsState β ν) (hF : Continuous F)
    (hd : DependsOn F ((S : Set Site)ᶜ)) {p : Site × Fin N} (hp : p.1 ∉ S) :
    ∫ σ, drift β ν S F p σ ^ 2 ∂ν.toMeasure ≤ gain ν F (insert p.1 (S : Set Site)) - gain ν F S := by
  let V : Set Site := insert p.1 (S : Set Site)
  let c : C(SpinConfiguration N, ℝ) := ⟨coord p, continuous_coord p⟩
  let G : C(SpinConfiguration N, ℝ) := ⟨F, hF⟩
  have hSV : (S : Set Site) ⊆ V := Set.subset_insert _ _
  have hP : MemLp (given ν S F) 2 ν.toMeasure := Markov.memLp_given ν S G
  have hQ : MemLp (given ν V F) 2 ν.toMeasure := Markov.memLp_given ν V G
  have hcV : StronglyMeasurable[observed N V] (coord p) :=
    Markov.stronglyMeasurable_of_dependsOn (T := c) fun σ τ he => by
      change (σ p.1).val p.2 = (τ p.1).val p.2
      rw [he p.1 (Set.mem_insert _ _)]
  have hmul {X : SpinConfiguration N → ℝ} (hX : Integrable X ν.toMeasure) :
      Integrable (X * coord p) ν.toMeasure := Markov.integrable_mul hX c
  have hci : Integrable (coord p) ν.toMeasure := Markov.integrable c ν
  have hFi : Integrable F ν.toMeasure := Markov.integrable G ν
  have a1 : predict β ν S (fun τ => F τ * coord p τ) =ᵐ[ν.toMeasure] given ν S (F * coord p) :=
    predict_ae hg (hF.mul (continuous_coord p)) fun σ τ he => by
      simp only [hd he, exterior_coord hp he]
  have a2 := predict_ae hg (continuous_coord p) (exterior_coord hp)
  have a3 := predict_ae hg hF hd
  have a4 : given ν S (given ν V (F * coord p)) =ᵐ[ν.toMeasure] given ν S (F * coord p) :=
    condExp_condExp_of_le (observed_mono hSV) (observed_le N V)
  have a5 : given ν V (F * coord p) =ᵐ[ν.toMeasure] given ν V F * coord p :=
    condExp_mul_of_stronglyMeasurable_right hcV (hmul hFi) hFi
  have a6 : given ν S (given ν V (F * coord p)) =ᵐ[ν.toMeasure] given ν S (given ν V F * coord p) :=
    condExp_congr_ae a5
  have a7 : given ν S (given ν S F * coord p) =ᵐ[ν.toMeasure] given ν S F * given ν S (coord p) :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
      (hmul integrable_condExp) hci
  have a8 : given ν S (given ν V F * coord p - given ν S F * coord p) =ᵐ[ν.toMeasure]
      given ν S (given ν V F * coord p) - given ν S (given ν S F * coord p) :=
    condExp_sub (hmul integrable_condExp) (hmul integrable_condExp) _
  have hX : MemLp (given ν V F * coord p - given ν S F * coord p) 2 ν.toMeasure := by
    rw [← sub_mul]
    refine (hQ.sub hP).mono ((hQ.sub hP).aestronglyMeasurable.mul (continuous_coord p).aestronglyMeasurable)
      (.of_forall fun σ => ?_)
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_coord_le p σ)
  calc
    _ = ∫ σ, given ν S (given ν V F * coord p - given ν S F * coord p) σ ^ 2 ∂ν.toMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [a1, a2, a3, a4, a6, a7, a8] with σ h1 h2 h3 h4 h6 h7 h8
      rw [h8, Pi.sub_apply, ← h6, h4, h7, Pi.mul_apply, drift, h1, h2, h3]
    _ ≤ ∫ σ, (given ν V F * coord p - given ν S F * coord p) σ ^ 2 ∂ν.toMeasure :=
      integral_condExp_sq_le hX S
    _ ≤ ∫ σ, (given ν V F σ - given ν S F σ) ^ 2 ∂ν.toMeasure := by
      refine integral_mono hX.integrable_sq (hQ.sub hP).integrable_sq fun σ => ?_
      simp only [Pi.sub_apply, Pi.mul_apply, ← sub_mul, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (abs_coord_le p σ))
    _ = _ := integral_given_sub_sq hF hSV

theorem hasRotation (hg : IsGibbsState β ν) : HasRotation β ν := by
  classical
  refine ⟨β ^ 2 * (6 * N) * (6 * N), by positivity, fun E S F hF hd => ?_⟩
  let D (x : Site) (σ : SpinConfiguration N) : ℝ :=
    if x ∈ S then β * ∑ p ∈ nearby S x, spinRate E (σ x).val p.2 * drift β ν S F p σ else 0
  have hdr {x : Site} {p : Site × Fin N} (hp : p ∈ nearby S x) : Continuous (drift β ν S F p) := by
    have hp' := (mem_nearby.mp hp).2
    have hm : DependsOn (fun τ => F τ * coord p τ) ((S : Set Site)ᶜ) := fun σ τ he => by
      change F σ * coord p σ = F τ * coord p τ
      rw [hd he, exterior_coord hp' he]
    exact (continuous_predict (hF.mul (continuous_coord p)) hm).sub
      ((continuous_predict hF hd).mul (continuous_predict (continuous_coord p) (exterior_coord hp')))
  refine ⟨D, fun x => ?_, fun x σ => ?_, fun x hx σ => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ S
    · simp only [D, hx, ite_true]
      refine continuous_const.mul (continuous_finsetSum _ fun p hp => ?_)
      have hv : Continuous fun σ : SpinConfiguration N => spinRate E (σ x).val :=
        (continuous_spinRate E).comp (continuous_subtypeVal.comp (continuous_apply x))
      exact ((PiLp.continuous_apply 2 _ p.2).comp hv).mul (hdr hp)
    · simp only [D, hx, ite_false]
      exact continuous_const
  · by_cases hx : x ∈ S
    · simp only [D, hx, ite_true]
      exact hasDerivAt_predict hF E hx σ
    · simp only [D, hx, ite_false]
      refine (hasDerivAt_const 0 (predict β ν S F σ)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      refine dependsOn_predict β ν S F fun z hz => Walk.swirlAt_of_ne ?_ t σ
      rintro rfl
      exact hx (Finset.mem_filter.mp hz).1
  · by_cases hs : x ∈ S
    · have h0 : nearby (N := N) S x = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
        hx (Finset.mem_filter.mpr ⟨hs, p.1, mem_nearby.mp hp⟩)
      simp [D, h0]
    · simp only [D, hs, ite_false]
  · have hm : gain ν F S ≤ gain ν F ↑(S ∪ cell x 1) :=
      gain_mono hF (Finset.coe_subset.mpr Finset.subset_union_left)
    by_cases hx : x ∈ S
    swap
    · simp only [D, hx, ite_false, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hm)
    have hi (p : Site × Fin N) (hp : p ∈ nearby S x) :
        Integrable (fun σ => drift β ν S F p σ ^ 2) ν.toMeasure :=
      ((hdr hp).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h1 (σ : SpinConfiguration N) : D x σ ^ 2 ≤
        β ^ 2 * (6 * N) * ∑ p ∈ nearby S x, drift β ν S F p σ ^ 2 := by
      simp only [D, hx, ite_true, mul_pow, mul_assoc (β ^ 2)]
      refine mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans ?_) (sq_nonneg _)
      refine mul_le_mul (card_nearby_le S x) (Finset.sum_le_sum fun p _ => ?_)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      rw [mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr ?_)
      exact (PiLp.norm_apply_le (spinRate E (σ x).val) p.2).trans (norm_spinRate_le E _)
    have h2 (p : Site × Fin N) (hp : p ∈ nearby S x) :
        ∫ σ, drift β ν S F p σ ^ 2 ∂ν.toMeasure ≤ gain ν F ↑(S ∪ cell x 1) - gain ν F S := by
      have hp' := mem_nearby.mp hp
      refine (integral_drift_sq_le hg hF hd hp'.2).trans (sub_le_sub_right (gain_mono hF ?_) _)
      refine Set.insert_subset ?_ (Finset.coe_subset.mpr Finset.subset_union_left)
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (mem_cell_of_adjacent hp'.1))
    refine (integral_mono_of_nonneg (.of_forall fun σ => sq_nonneg _)
      ((integrable_finsetSum _ hi).const_mul _) (.of_forall h1)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ hi, mul_assoc _ (6 * (N:ℝ)) (_ - _)]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ _ h2).trans ?_) (by positivity)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_nearby_le S x) (sub_nonneg.mpr hm)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
