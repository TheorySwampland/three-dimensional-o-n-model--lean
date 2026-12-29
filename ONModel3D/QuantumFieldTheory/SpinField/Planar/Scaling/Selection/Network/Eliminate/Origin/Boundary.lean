module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
import ONModel3D.StatisticalMechanics.GibbsLimit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! A bounded exterior insertion can be replaced by a wall reading
without changing its pairing against an interior input. Its square
integral is bounded by the square integral of the full box predictor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Boundary

open Critical Filter MeasureTheory NonGaussian Stress.Fixed StatisticalMechanics
open Stress.Fixed.Construction (cubeWall wall_dependsOn)
open Recovery.Cell (information information_le information_eq measurable_local)
open Recovery.Relay.Label (integral_mul_condExp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem pair_update (hν : IsFreeBoundaryState betaChi ν) {Λ : Finset Site}
    {F G : Observable} (hF : IsBoundedObservable F) (hG : IsBoundedObservable G)
    (he : DependsOn G (Λ : Set Site)ᶜ) :
    (∫ σ, gibbsAverage Λ F σ * G σ ∂ν.toMeasure) =
      ∫ σ, F σ * G σ ∂ν.toMeasure := by
  refine integral_gibbsAverage_mul (free_isGibbs hν) hF hG fun σ η => he ?_
  intro i hi
  exact dite_eq_right hi

private theorem gibbs_bound {Λ : Finset Site} {F : Observable} {M : ℝ}
    (hF : ∀ σ, |F σ| ≤ M) (σ : SpinConfiguration 2) :
    |gibbsAverage Λ F σ| ≤ M := by
  simpa only [gibbsAverage, probReal_univ, mul_one, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := F) (μ := (updateLaw betaChi Λ σ).toMeasure)
      (C := M) (.of_forall fun τ => (Real.norm_eq_abs _).trans_le (hF τ))

private theorem square_bounded {F : Observable} (hF : IsBoundedObservable F) :
    IsBoundedObservable (fun σ => F σ ^ 2) := by
  simpa only [sq] using hF.mul hF

private theorem gibbs_square (hν : IsFreeBoundaryState betaChi ν) {Λ : Finset Site}
    {F : Observable} (hF : IsBoundedObservable F) :
    (∫ σ, (gibbsAverage Λ F σ)^2 ∂ν.toMeasure) ≤
      ∫ σ, (F σ)^2 ∂ν.toMeasure := by
  have h₂ := square_bounded hF
  rw [integral_update_of_gibbs (free_isGibbs hν) Λ (h₂.integrable ν)]
  refine integral_mono ((square_bounded (hF.gibbsAverage Λ)).integrable ν)
    ((h₂.gibbsAverage Λ).integrable ν) fun σ => ?_
  exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow 2).continuousOn
    isClosed_univ (.of_forall fun _ => Set.mem_univ _)
      (hF.integrable (updateLaw betaChi Λ σ)) (h₂.integrable (updateLaw betaChi Λ σ))

/-- A pointwise bounded replacement supported on the outermost layer. -/
theorem on_wall (hν : IsFreeBoundaryState betaChi ν) {r N : ℕ} {M : ℝ}
    (X : Wall.Test r) {Y : Observable} (hY : IsBoundedObservable Y) (hM : ∀ σ, |Y σ| ≤ M)
    (hy : DependsOn Y (box N : Set Site)ᶜ) (hr : r < N) :
    ∃ H : Observable, IsBoundedObservable H ∧ (∀ σ, |H σ| ≤ M) ∧
      DependsOn H (cubeWall N : Set Site) ∧
      (∫ σ, X.val σ * Y σ ∂ν.toMeasure) = (∫ σ, X.val σ * H σ ∂ν.toMeasure) ∧
      (∫ σ, (H σ)^2 ∂ν.toMeasure) ≤
        ∫ σ, ((ν.toMeasure[Y | information (box N : Set Site)]) σ)^2 ∂ν.toMeasure := by
  let Λ := box (N-1)
  let J := ν.toMeasure[Y | information (box N : Set Site)]
  let C (σ : SpinConfiguration 2) := max (-M) (min M (J σ))
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hM₀ : 0 ≤ M := (abs_nonneg (Y σ₀)).trans (hM σ₀)
  have hK := information_le (box N : Set Site)
  have hC₀ : ∀ σ, |C σ| ≤ M := fun σ =>
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_nonpos.mpr hM₀ |>.trans hM₀) (min_le_left _ _)⟩
  have hCm : Measurable[information (box N : Set Site)] C :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hC : IsBoundedObservable C := ⟨hCm.mono hK le_rfl, M, hC₀⟩
  have hCJ : C =ᵐ[ν.toMeasure] J := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs
      (m := information (box N : Set Site)) (μ := ν.toMeasure) (.of_forall hM)] with σ hσ
    obtain ⟨h₁,h₂⟩ := abs_le.mp (show |J σ| ≤ M from hσ)
    change max (-M) (min M (J σ)) = J σ
    rw [min_eq_right h₂, max_eq_right h₁]
  have hCd : DependsOn C (box N : Set Site) := by
    apply CenterPlane.dependsOn_of_observed
    rw [← information_eq]
    exact hCm
  let Z := gibbsAverage Λ X.val
  let H := gibbsAverage Λ C
  have hX := X.property.1
  have hZ : IsBoundedObservable Z := hX.gibbsAverage _
  have hH : IsBoundedObservable H := hC.gibbsAverage _
  have hZw : DependsOn Z (cubeWall N : Set Site) :=
    wall_dependsOn (Nat.zero_lt_of_lt hr) hX.1 (dependsOn_box_mono hr.le X.property.2)
  have hHw : DependsOn H (cubeWall N : Set Site) :=
    wall_dependsOn (Nat.zero_lt_of_lt hr) hC.1 hCd
  have hwall : (cubeWall N : Set Site) ⊆ (Λ : Set Site)ᶜ :=
    fun _ hi => (Finset.mem_sdiff.mp hi).2
  have hYout : DependsOn Y (Λ : Set Site)ᶜ := by
    apply hy.mono
    intro i hi hj
    exact (show i ∉ box N from hi) (Cut.box_subset (Nat.sub_le N 1) hj)
  have hZm : Measurable[information (box N : Set Site)] Z :=
    measurable_local hZ.1 (hZw.mono fun _ hi => (Finset.mem_sdiff.mp hi).1)
  have hpair : (∫ σ, Y σ * Z σ ∂ν.toMeasure) = ∫ σ, J σ * Z σ ∂ν.toMeasure :=
    integral_mul_condExp hK (hY.integrable ν) hZm ((hY.mul hZ).integrable ν)
  refine ⟨H,hH,gibbs_bound hC₀,hHw,?_,?_⟩
  · calc
      _ = ∫ σ, Z σ * Y σ ∂ν.toMeasure := (pair_update hν hX hY hYout).symm
      _ = ∫ σ, J σ * Z σ ∂ν.toMeasure := by
        simpa only [mul_comm (Z _)] using hpair
      _ = ∫ σ, C σ * Z σ ∂ν.toMeasure :=
        integral_congr_ae (hCJ.symm.mul (Filter.EventuallyEq.rfl : Z =ᵐ[ν.toMeasure] Z))
      _ = ∫ σ, Z σ * H σ ∂ν.toMeasure := by
        simpa only [mul_comm (Z _)] using (pair_update hν hC hZ (hZw.mono hwall)).symm
      _ = _ := pair_update hν hX hH (hHw.mono hwall)
  · exact (gibbs_square hν hC).trans_eq
      (integral_congr_ae (hCJ.fun_comp (fun t : ℝ => t^2)))

/-- Move the insertion to the exterior of the strict interior cube. -/
theorem represent (hν : IsFreeBoundaryState betaChi ν) {r N : ℕ} {M : ℝ}
    (X : Wall.Test r) {Y : Observable} (hY : IsBoundedObservable Y) (hM : ∀ σ, |Y σ| ≤ M)
    (hy : DependsOn Y (box N : Set Site)ᶜ) (hr : r < N) :
    ∃ H : Observable, IsBoundedObservable H ∧ (∀ σ, |H σ| ≤ M) ∧
      DependsOn H (box (N-1) : Set Site)ᶜ ∧
      (∫ σ, X.val σ * Y σ ∂ν.toMeasure) = (∫ σ, X.val σ * H σ ∂ν.toMeasure) ∧
      (∫ σ, (H σ)^2 ∂ν.toMeasure) ≤
        ∫ σ, ((ν.toMeasure[Y | information (box N : Set Site)]) σ)^2 ∂ν.toMeasure := by
  obtain ⟨H,hb,hh,hd,he,hs⟩ := on_wall hν X hY hM hy hr
  exact ⟨H,hb,hh,hd.mono fun _ hi => (Finset.mem_sdiff.mp hi).2,he,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Boundary
end
