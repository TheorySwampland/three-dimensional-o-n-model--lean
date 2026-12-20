module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AngleLaw
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Circle.AlignedUpdate
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Double

/-! Projected planar pair comparison in continuity/resample.md, lines
120–122 and embedding/charge-axis.md, lines 14–22. Both radii multiply
the circle reading, including for a vanishing radius or coincident sites. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open Charge (discRadius discRadius_nonneg joinSpin)
open Amplitude (alignedExterior alignedUpdate circleLaw inside regenerate updateSample
  first_join second_join integral_circleLaw pr_alignedExterior continuous_coordinate
  continuous_regenerate_pr continuous_aligned_regenerate integral_regenerate integral_alignedUpdate)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {D : Finset Site} {x y : Site}

theorem regenerate_plane_eq (hij : i ≠ j) (β : ℝ) (hx : x ∈ D) (hy : y ∈ D)
    (H : C(Record i j,ℝ)) {U : Record i j} (τ : SpinConfiguration N) (hp : pr i j τ = U) :
    regenerate hij β D U τ (fun σ => H (pr i j σ) *
      ((σ x).val i * (σ y).val i + (σ x).val j * (σ y).val j)) =
      H U * discRadius (U x) * discRadius (U y) *
        ∫ z, XY.realTest (XY.evaluation (⟨x,hx⟩ : ↥D) / XY.evaluation ⟨y,hy⟩) 1 z
          ∂(circleLaw hij β τ (inside D U)).toMeasure := by
  rw [regenerate,← integral_circleLaw,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hpr : pr i j (updateSample hij τ (inside D U) z) = U := by
    rw [← hp]
    funext a
    by_cases ha : a ∈ D <;> simp [pr,updateSample,fillRegion,Charge.joined,inside,ha]
  have hj (a : Site) (ha : a ∈ D) :
      updateSample hij τ (inside D U) z a = joinSpin hij (U a,z ⟨a,ha⟩) := by
    simp only [updateSample,fillRegion,dite_eq_left ha,Charge.joined,inside]
  have hr : XY.realTest (XY.evaluation (⟨x,hx⟩ : ↥D) / XY.evaluation ⟨y,hy⟩) 1 z =
      XY.re (z ⟨x,hx⟩ / z ⟨y,hy⟩) := by
    change XY.re (z ⟨x,hx⟩ / z ⟨y,hy⟩ * 1) = _
    rw [mul_one]
  dsimp only
  rw [hpr,hj x hx,hj y hy,first_join,first_join,second_join,second_join,hr,XY.real_div]
  unfold XY.re XY.im
  ring

theorem regenerate_plane_le_aligned (hij : i ≠ j) (hβ : 0 ≤ β) (hx : x ∈ D) (hy : y ∈ D)
    (H : C(Record i j,ℝ)) (hH : ∀ U, 0 ≤ H U) (τ : SpinConfiguration N) :
    regenerate hij β D (pr i j τ) τ (fun σ => H (pr i j σ) *
      ((σ x).val i * (σ y).val i + (σ x).val j * (σ y).val j)) ≤
    regenerate hij β D (pr i j τ) (alignedExterior hij (pr i j τ)) (fun σ => H (pr i j σ) *
      ((σ x).val i * (σ y).val i + (σ x).val j * (σ y).val j)) := by
  rw [regenerate_plane_eq hij β hx hy H τ rfl,
    regenerate_plane_eq hij β hx hy H _ (pr_alignedExterior hij (pr i j τ))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (mul_nonneg (hH _) (discRadius_nonneg _)) (discRadius_nonneg _))
  have he : Amplitude.extend τ (inside D (pr i j τ)) = pr i j τ := by
    funext a
    by_cases ha : a ∈ D <;> simp [Amplitude.extend,inside,ha]
  have h := Length.circleLaw_le_aligned hij hβ τ (inside D (pr i j τ))
    (XY.evaluation ⟨x,hx⟩ / XY.evaluation ⟨y,hy⟩) 1
  simpa only [he] using h

theorem integral_plane_le_alignedUpdate {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hij : i ≠ j) (hβ : 0 ≤ β) (hμ : IsGibbsState β μ) (hx : x ∈ D) (hy : y ∈ D)
    (H : C(Record i j,ℝ)) (hH : ∀ U, 0 ≤ H U) :
    (∫ σ, H (pr i j σ) *
      ((σ x).val i * (σ y).val i + (σ x).val j * (σ y).val j) ∂μ.toMeasure) ≤
    ∫ σ, H (pr i j σ) *
      ((σ x).val i * (σ y).val i + (σ x).val j * (σ y).val j)
        ∂(alignedUpdate hij β D μ).toMeasure := by
  have hc (k : Fin N) (a : Site) : Continuous (fun σ : SpinConfiguration N => (σ a).val k) :=
    (continuous_apply a).comp (continuous_coordinate k)
  have hF : Continuous (fun σ : SpinConfiguration N => H (pr i j σ) *
      ((σ x).val i * (σ y).val i + (σ x).val j * (σ y).val j)) :=
    (H.continuous.comp (continuous_pr i j)).mul
      (((hc i x).mul (hc i y)).add ((hc j x).mul (hc j y)))
  rw [integral_alignedUpdate hij β D μ hF,← integral_regenerate hij hμ D hF]
  exact integral_mono
    ((continuous_regenerate_pr hij β D hF).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_aligned_regenerate hij β D hF).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (regenerate_plane_le_aligned hij hβ hx hy H hH)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
