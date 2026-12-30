module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The difference of two bonds of different directions at the origin has a
prediction which is small in the critical unit. Its mirror pairing is at
most the square of its projection on a ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis

open Critical MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Stress.Fixed.Shell (mirror)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Bond (ball P D)
open Bond.Single (vector predicted)
open Exterior.Rotation (turn)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (d : Fin 3)

private theorem predicted_sub (r : ℝ) (F G : C(SpinConfiguration 2,ℝ)) :
    predicted ν r (F - G) = predicted ν r F - predicted ν r G := by
  have hi (F : C(SpinConfiguration 2,ℝ)) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
      Integrable F μ.toMeasure := F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold predicted vector
  rw [← map_sub]
  congr 1
  ext σ
  simp only [ContinuousMap.coe_mk,ContinuousMap.sub_apply]
  rw [← integral_updateLaw,← integral_updateLaw,← integral_updateLaw,
    ← integral_sub (hi F _) (hi G _)]
  rfl

theorem gap_predicted (r : ℝ) : predicted ν r (gap d) = P ν r 0 - axis d ν r := by
  have he : gap d = Unit.U ν 0 - turned d (Unit.U ν 0) := by
    ext σ
    change bondValue 2 (0,0) σ - bondValue 2 (0,d) σ =
      (bondValue 2 (0,0) σ - readings ν (bondValue 2 (0,0))) -
        (bondValue 2 (0,0) (σ ∘ turn d) - readings ν (bondValue 2 (0,0)))
    rw [Exterior.Rotation.bond]
    ring
  rw [he,predicted_sub,Bond.Single.predicted_heat,predicted_turned]
  congr 2
  ext σ
  exact (Bond.wall_origin ν r (σ ∘ turn d)).symm

theorem mirror_wall (hν : IsFreeBoundaryState betaChi ν) {F : C(SpinConfiguration 2,ℝ)}
    (hF : DependsOn F (box 1 : Set Site)) {h : ℕ} (hh : 2 ≤ h) :
    mirror ν F h ≤ ‖predicted ν ((h - 1 : ℕ) : ℝ) F‖ := by
  let Λ := box (h-1)
  let V : C(SpinConfiguration 2,ℝ) := ⟨_,continuous_resample betaChi Λ F⟩
  have hV : Stress.Fixed.gibbsAverage Λ F = V := funext fun σ => integral_updateLaw betaChi Λ σ F
  have hb := IsBoundedObservable.of_continuous F.continuous
  have hm := Shell.mirror_resample hν (show h - 1 < h by omega) hb
    (hF.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))))
  have hV₂ : ‖vector ν V‖^2 = ∫ σ, V σ * V σ ∂ν.toMeasure := by
    rw [← real_inner_self_eq_norm_sq,vector,ContinuousMap.inner_toLp]
    rfl
  have hsub : ball ((h - 1 : ℕ) : ℝ) ⊆ Λ := by
    refine (Finset.filter_subset _ _).trans (Critical.Cut.box_subset ?_)
    rw [Nat.ceil_natCast]
  have hx := Bond.exterior_pair hν Λ F V fun σ η => resample_fill betaChi Λ F σ η
  have hy := Bond.exterior_pair hν (ball ((h - 1 : ℕ) : ℝ)) F V fun σ η =>
    Bond.wall_fill_of_subset hsub F σ η
  have hz : ⟪predicted ν ((h - 1 : ℕ) : ℝ) F,vector ν V⟫_ℝ = ‖vector ν V‖^2 := by
    rw [hV₂,predicted,vector,vector,ContinuousMap.inner_toLp]
    simp only [starRingEnd_apply,star_trivial]
    refine Eq.trans ?_ (hy.symm.trans hx)
    exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)
  have hle : ‖vector ν V‖ ≤ ‖predicted ν ((h - 1 : ℕ) : ℝ) F‖ := by
    have hc := real_inner_le_norm (predicted ν ((h - 1 : ℕ) : ℝ) F) (vector ν V)
    rw [hz,sq] at hc
    rcases (norm_nonneg (vector ν V)).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      exact norm_nonneg _
    exact le_of_mul_le_mul_right hc h₀
  refine le_trans ?_ hle
  rw [← hm,hV,mirror]
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
  rw [hV₂]
  let W : C(SpinConfiguration 2,ℝ) := ⟨fun σ => V (σ ∘ axisReflection 2 (2 * h)),
    V.continuous.comp (continuous_pi fun x => continuous_apply _)⟩
  have hi (G : C(SpinConfiguration 2,ℝ)) : Integrable G ν.toMeasure :=
    G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hflip : ∫ σ, W σ * W σ ∂ν.toMeasure = ∫ σ, V σ * V σ ∂ν.toMeasure :=
    Shell.integral_flip hν 2 (2 * h) (V.continuous.mul V.continuous).measurable
  have hmono := integral_mono (hi (V * W)) ((hi (V * V)).add (hi (W * W)) |>.const_mul (1/2))
    fun σ => show V σ * W σ ≤ 1/2 * (V σ * V σ + W σ * W σ) by nlinarith only [sq_nonneg (V σ - W σ)]
  refine hmono.trans_eq ?_
  rw [integral_const_mul]
  change 1/2 * ∫ σ, ((V * V) σ + (W * W) σ) ∂ν.toMeasure = _
  rw [integral_add (hi _) (hi _)]
  change 1/2 * ((∫ σ, V σ * V σ ∂ν.toMeasure) + ∫ σ, W σ * W σ ∂ν.toMeasure) = _
  rw [hflip]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis
