module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Variance
public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ScalarFluctuationBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One spin component at fixed orthogonal projection. The expected
conditional covariances decay like a stretched exponential, conditional
variances are bounded by the squared weights, and on the Newton scale the
fluctuation of the component around its conditional mean has second moment of
order R⁻², continuity/scalar-variance/projection.md and field.md. -/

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

open QuantumFieldTheory.SpinField (SpinTest)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale scalarSampleWeight sampleSeminorm
  samplePoint sampleConstant sampleConstant_pos sum_scalarSampleWeight_sq_le
  summable_norm_sample)
open scoped ProbabilityTheory

/-- Conditional covariances at fixed projection, projection.md (1). The
constant is uniform over all states selected by a field of strength at most
`H₀` whose mean has component at least `m` along the axis. -/
theorem exists_expectedCovariance_decay (N : ℕ+) (hβ : 0 < β) {m : ℝ} (hm : 0 < m) (H₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ν : ProbabilityMeasure (SpinConfiguration N)) (e u : Spin N) (H : ℝ),
      IsSelectedState β e H ν → H ≤ H₀ → m ≤ ⟪u.val, magnetization ν⟫_ℝ → ∀ x y : Site,
        0 ≤ expectedCovariance ν u (fun σ => height u (σ x)) (fun σ => height u (σ y)) ∧
        expectedCovariance ν u (fun σ => height u (σ x)) (fun σ => height u (σ y)) ≤
          expectedCovariance ν u (signOf u x) (signOf u y) ∧
        expectedCovariance ν u (signOf u x) (signOf u y) ≤
          9 * Real.exp (-(c * dist x y ^ (1/4 : ℝ))) := by
  obtain ⟨c, hc, h⟩ := exists_covariance_decay N hβ hm H₀
  refine ⟨c, hc, fun ν e u H hν hH hu x y => ?_⟩
  have hp := (hν.axis_pos (hm.trans_le hu)).le
  have h1 := expectedCovariance_mem hν hβ u hp x y
  exact ⟨h1.1, h1.2, (expectedCovariance_signs hν hβ u hp x y).trans_le (h ν e u H hν hH hu x y)⟩

/-- Conditional variances at fixed projection, projection.md (3). -/
theorem exists_variance_bound (N : ℕ+) (hβ : 0 < β) {m : ℝ} (hm : 0 < m) (H₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : ProbabilityMeasure (SpinConfiguration N)) (e u : Spin N) (H : ℝ),
      IsSelectedState β e H ν → H ≤ H₀ → m ≤ ⟪u.val, magnetization ν⟫_ℝ →
        ∀ (S : Finset Site) (b : Site → ℝ),
          let T := fun σ : SpinConfiguration N => ∑ x ∈ S, b x * height u (σ x)
          (∫ σ, (T σ - ν.toMeasure[T | projected u] σ)^2 ∂ν.toMeasure) ≤ C * ∑ x ∈ S, (b x)^2 := by
  obtain ⟨c, hc, h⟩ := exists_expectedCovariance_decay N hβ hm H₀
  have hs : 0 < ∑' z, stretched c z :=
    (summable_stretched hc).tsum_pos (stretched_nonneg c) 0 (Real.exp_pos _)
  refine ⟨9 * ∑' z, stretched c z, by positivity, fun ν e u H hν hH hu S b => ?_⟩
  intro T
  refine (hν.integral_sq_frozen hβ u (hν.axis_pos (hm.trans_le hu)).le S b).trans_le ?_
  refine form_le hc (fun x y => ?_) S b
  obtain ⟨h1, h2, h3⟩ := h ν e u H hν hH hu x y
  rw [abs_of_nonneg h1]
  exact h2.trans h3

/-- The same bound for absolutely summable weights on the whole lattice. -/
theorem variance_tsum_le {C : ℝ} {u : Spin N} (ν : ProbabilityMeasure (SpinConfiguration N))
    (hC : ∀ (S : Finset Site) (b : Site → ℝ),
      let T := fun σ : SpinConfiguration N => ∑ x ∈ S, b x * height u (σ x)
      (∫ σ, (T σ - ν.toMeasure[T | projected u] σ)^2 ∂ν.toMeasure) ≤ C * ∑ x ∈ S, (b x)^2)
    (hν : IsSelectedState β e H ν) (hβ : 0 < β) (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ)
    {b : Site → ℝ} (hb : Summable fun x => |b x|) {B : ℝ}
    (hB : ∀ S : Finset Site, C * ∑ x ∈ S, (b x)^2 ≤ B) :
    let T := fun σ : SpinConfiguration N => ∑' x, b x * height u (σ x)
    (∫ σ, (T σ - ν.toMeasure[T | projected u] σ)^2 ∂ν.toMeasure) ≤ B := by
  intro T
  let P (S : Finset Site) (σ : SpinConfiguration N) := ∑ x ∈ S, b x * height u (σ x)
  let M := ∑' x, |b x|
  have hle (x : Site) (σ : SpinConfiguration N) : |b x * height u (σ x)| ≤ |b x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_height_le u _)
  have hsum (σ : SpinConfiguration N) : Summable fun x => b x * height u (σ x) :=
    .of_norm_bounded hb fun x => hle x σ
  have hPb (S : Finset Site) (σ : SpinConfiguration N) : |P S σ| ≤ M :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hle x σ).trans
      (hb.sum_le_tsum S fun _ _ => abs_nonneg _))
  have hPt (σ : SpinConfiguration N) : Tendsto (fun S => P S σ) atTop (𝓝 (T σ)) :=
    (hsum σ).hasSum
  have hTb (σ : SpinConfiguration N) : |T σ| ≤ M :=
    le_of_tendsto (hPt σ).abs (.of_forall fun S => hPb S σ)
  have hPm (S : Finset Site) : Measurable (P S) :=
    Finset.measurable_sum _ fun x _ => (measurable_height u x).const_mul _
  have hTm : Measurable T := measurable_of_tendsto_metrizable' atTop hPm (tendsto_pi_nhds.mpr hPt)
  let g (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :=
    ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure
  have hgm {F : SpinConfiguration N → ℝ} (hF : Measurable F) : Measurable (g F) :=
    ((stronglyMeasurable_frozen u hβ.le e H hF).mono (projected_le u)).measurable
  have hgb {F : SpinConfiguration N → ℝ} (hF : ∀ σ, |F σ| ≤ M) (σ : SpinConfiguration N) :
      |g F σ| ≤ M := by
    refine (norm_integral_le_of_norm_le_const (f := F) (C := M)
      (ae_of_all _ fun τ => hF τ)).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hgt (σ : SpinConfiguration N) : Tendsto (fun S => g (P S) σ) atTop (𝓝 (g T σ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (.of_forall fun S => (hPm S).aestronglyMeasurable)
      (.of_forall fun S => ae_of_all _ fun τ => hPb S τ) (integrable_const _)
      (ae_of_all _ hPt)
  have he {F : SpinConfiguration N → ℝ} (hF : Measurable F) (hFb : ∀ σ, |F σ| ≤ M) :
      (∫ σ, (F σ - ν.toMeasure[F | projected u] σ)^2 ∂ν.toMeasure) =
        ∫ σ, (F σ - g F σ)^2 ∂ν.toMeasure :=
    integral_congr_ae ((hν.condExp_eq hβ u hu hF hFb).mono fun σ hσ =>
      congrArg (fun z => (F σ - z)^2) hσ.symm)
  have hlim : Tendsto (fun S => ∫ σ, (P S σ - g (P S) σ)^2 ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, (T σ - g T σ)^2 ∂ν.toMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2*M)^2)
      (.of_forall fun S => (((hPm S).sub (hgm (hPm S))).pow_const 2).aestronglyMeasurable)
      (.of_forall fun S => ae_of_all _ fun σ => ?_) (integrable_const _)
      (ae_of_all _ fun σ => ((hPt σ).sub (hgt σ)).pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    linarith only [hPb S σ, hgb (hPb S) σ]
  rw [he hTm hTb]
  refine le_of_tendsto hlim (.of_forall fun S => ?_)
  rw [← he (hPm S) (hPb S)]
  exact (hC S b).trans (hB S)

/-- On the Newton scale the component differs from its conditional mean at
fixed projection by a field with second moment of order `R⁻²`. -/
theorem exists_fluctuation_bound (N : ℕ+) (hβ : 0 < β) {m : ℝ} (hm : 0 < m) (H₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : ProbabilityMeasure (SpinConfiguration N)) (e u : Spin N) (H : ℝ),
      IsSelectedState β e H ν → H ≤ H₀ → m ≤ ⟪u.val, magnetization ν⟫_ℝ →
        ∀ (f : SpinTest 1) (R : Scale), 1 ≤ R.val →
          let T := fun σ : SpinConfiguration N => ∑' x, scalarSampleWeight R f x * height u (σ x)
          (∫ σ, (T σ - ν.toMeasure[T | projected u] σ)^2 ∂ν.toMeasure) ≤
            C * (sampleSeminorm 1 f)^2 * R.val⁻¹^2 := by
  obtain ⟨C, hC, h⟩ := exists_variance_bound N hβ hm H₀
  refine ⟨C * sampleConstant, mul_pos hC sampleConstant_pos, fun ν e u H hν hH hu f R hR => ?_⟩
  refine variance_tsum_le (C := C) ν (h ν e u H hν hH hu) hν hβ
    (hν.axis_pos (hm.trans_le hu)).le ?_ fun S => ?_
  · have hs := (summable_norm_sample R f).mul_left |R.val ^ (-(5 : ℝ)/2)|
    refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
    rw [scalarSampleWeight, abs_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (f (samplePoint R x)) 0) (abs_nonneg _)
  · refine (mul_le_mul_of_nonneg_left (sum_scalarSampleWeight_sq_le hR f S) hC.le).trans_eq ?_
    ring

/-- A phase without a field whose mean points along `e`. -/
theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.Stiffness.IsPhase.selected
    (hν : IsPhase β ν) (hm : magnetization ν = spontaneousMagnetization N β • e.val) :
    IsSelectedState β e 0 ν :=
  ⟨le_rfl, hν.stationary, isFieldGibbs_zero.mpr hν.gibbs, fun _ => hm, fun h => (lt_irrefl _ h).elim⟩

/-- An ergodic state whose mean is not zero and has maximal length. -/
theorem exists_selected (hν : IsErgodicGibbsState β ν)
    (hl : ‖magnetization ν‖ = spontaneousMagnetization N β) (h0 : magnetization ν ≠ 0) :
    ∃ e : Spin N, magnetization ν = spontaneousMagnetization N β • e.val ∧
      IsSelectedState β e 0 ν := by
  have hn : ‖magnetization ν‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  let e : Spin N := ⟨‖magnetization ν‖⁻¹ • magnetization ν, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
  have he : magnetization ν = spontaneousMagnetization N β • e.val := by
    rw [← hl]
    exact (smul_inv_smul₀ hn _).symm
  exact ⟨e, he, IsPhase.selected ⟨hν.2.1, hν.1, hl⟩ he⟩

/-- The decay in one ergodic state of maximal mean without a field, along any
axis on which the mean has a positive component. -/
theorem exists_ergodic_decay (hβ : 0 < β) (hν : IsErgodicGibbsState β ν)
    (hl : ‖magnetization ν‖ = spontaneousMagnetization N β) (u : Spin N)
    (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ x y : Site,
      0 ≤ expectedCovariance ν u (fun σ => height u (σ x)) (fun σ => height u (σ y)) ∧
      expectedCovariance ν u (fun σ => height u (σ x)) (fun σ => height u (σ y)) ≤
        expectedCovariance ν u (signOf u x) (signOf u y) ∧
      expectedCovariance ν u (signOf u x) (signOf u y) ≤
        9 * Real.exp (-(c * dist x y ^ (1/4 : ℝ))) := by
  obtain ⟨e, _, he⟩ := exists_selected hν hl fun h => by
    rw [h, inner_zero_right] at hu
    exact lt_irrefl _ hu
  obtain ⟨c, hc, h⟩ := exists_expectedCovariance_decay N hβ hu 0
  exact ⟨c, hc, h ν e u 0 he le_rfl le_rfl⟩

/-- The only stationary Gibbs state of a positive field. -/
theorem selectedState_selected (hN : 2 ≤ N.val) (hβ : 0 < β) (e : Spin N) (hH : 0 < H) :
    IsSelectedState β e H (selectedState N β e H) := by
  have h := ((selectsPhases hN).positive β hβ e H hH _).mpr rfl
  exact ⟨hH.le, h.1, h.2, fun h0 => (hH.ne' h0).elim, fun _ => hN⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
