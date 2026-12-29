module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer of an untruncated magnetic coordinate across the true and
the first-harmonic window laws using their two second moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Mean

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget.Trial.Relay
open scoped Real

local notation "Ω" => SpinConfiguration 2

private theorem loss_test_square {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p q f : X → ℝ} {B : ℝ} (hp : Continuous p) (hq : Continuous q) (hf : Continuous f)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (h₂ : 2 * ((∫ x, f x ^ 2 * p x ∂μ) + ∫ x, f x ^ 2 * q x ∂μ) ≤ B) :
    |(∫ x, f x * p x ∂μ) - ∫ x, f x * q x ∂μ| ≤ √B * √(loss μ p q) := by
  let d (x : X) := √(p x) - √(q x)
  let u (x : X) := f x * (√(p x) + √(q x))
  have hd : Continuous d := hp.sqrt.sub hq.sqrt
  have hu : Continuous u := hf.mul (hp.sqrt.add hq.sqrt)
  have hi₁ := ((hf.pow 2).mul hp).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hi₂ := ((hf.pow 2).mul hq).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hu₂ : (∫ x, u x ^ 2 ∂μ) ≤ B := by
    have h := integral_mono ((hu.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hi₁.add hi₂).const_mul 2) (fun x => show u x ^ 2 ≤ 2 * (f x ^ 2 * p x + f x ^ 2 * q x) by
        dsimp only [u]
        rw [mul_pow]
        have he : (√(p x) + √(q x)) ^ 2 ≤ 2 * (p x + q x) := by
          nlinarith only [Real.sq_sqrt (hp₀ x), Real.sq_sqrt (hq₀ x),
            sq_nonneg (√(p x) - √(q x))]
        calc
          _ ≤ f x ^ 2 * (2 * (p x + q x)) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
          _ = _ := by ring)
    erw [integral_const_mul, integral_add hi₁ hi₂] at h
    exact h.trans h₂
  erw [← integral_sub ((hf.mul hp).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _))
    ((hf.mul hq).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [Pi.mul_apply]
  have he : (fun x => f x * p x - f x * q x) = fun x => d x * u x := by
    funext x
    dsimp only [d, u]
    rw [show ∀ a b c : ℝ, (a - b) * (c * (a + b)) = c * a ^ 2 - c * b ^ 2
      from by intros; ring, Real.sq_sqrt (hp₀ x), Real.sq_sqrt (hq₀ x)]
  rw [he]
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt (f := d) (g := u) (ρ := μ)
    ((hd.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hu.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))).trans ?_
  rw [mul_comm (√B)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu₂) (Real.sqrt_nonneg _)

private theorem continuous_coord (F : Finset Site) (a : ℝ) (i : Fin 2) :
    Continuous fun σ => reading F a σ i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_reading F a)

/-- The mean of the linear window in the actual finite-volume update. -/
def read (β : ℝ) (D F : Finset Site) (a : ℝ) (σ : Ω) (i : Fin 2) : ℝ :=
  ∫ τ, reading F a τ i ∂(updateLaw β D σ).toMeasure

theorem continuous_read (β : ℝ) (D F : Finset Site) (a : ℝ) (i : Fin 2) :
    Continuous fun σ => read β D F a σ i :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,continuous_coord F a i⟩ : C(Ω,ℝ))).comp (continuous_updateLaw 2 β D)

theorem read_on_boundary (β : ℝ) {D F : Finset Site} (hF : F ⊆ D)
    {σ τ : Ω} (h : ∀ x ∈ neighborhood D \ D, σ x = τ x) (a : ℝ) (i : Fin 2) :
    read β D F a σ i = read β D F a τ i :=
  update_on_boundary β h (continuous_coord F a i) (fun _ _ he =>
    congrArg (fun u : SpinSpace 2 => u i) (reading_congr
      (fun x hx => he x (subset_neighborhood D (hF hx))) a))

theorem read_average (β : ℝ) {D₀ D : Finset Site} (h : D₀ ⊆ D)
    (F : Finset Site) (a : ℝ) (σ : Ω) (i : Fin 2) :
    average β D (read β D₀ F a) σ i = read β D F a σ i :=
  ((LayerBridge.Exterior.updates_kernel β h σ).integral
    ((continuous_coord F a i).integrable_of_hasCompactSupport (.of_compactSpace _))).symm

private theorem centered {β : ℝ} {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState β ν)
    (F : Finset Site) (a : ℝ) (i : Fin 2) :
    (∫ σ, reading F a σ i ∂ν.toMeasure) = 0 := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  let f (μ : ProbabilityMeasure Ω) := ∫ σ, reading F a σ i ∂μ.toMeasure
  have he : f (rotateLaw U ν) = f ν := congrArg f (rotate_free U hν)
  unfold f rotateLaw at he
  erw [ProbabilityMeasure.toMeasure_map, integral_map (rotateConfig U).measurable.aemeasurable
    (continuous_coord F a i).aestronglyMeasurable] at he
  have h (σ : Ω) : reading F a (rotateConfig U σ) i = -reading F a σ i :=
    (congrArg (fun w : SpinSpace 2 => w i) (covariant_reading F a U σ)).trans rfl
  simp only [h, integral_neg] at he
  linarith

theorem transfer {β : ℝ} {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState β ν)
    {D C F : Finset Site} (hμ : ResamplesWindow β C ν) (hC : C ⊆ D) (hF : F ⊆ C)
    (a : ℝ) (v : Ω → Fin 2 → ℝ) (σ : Ω) (i : Fin 2)
    {A B : ℝ} (hA : (∫ τ, ‖reading F a τ‖ ^ 2 ∂(updateLaw β D σ).toMeasure) ≤ A)
    (hB : (∫ τ, ‖reading F a τ‖ ^ 2 ∂ν.toMeasure) ≤ B)
    (hq : ∀ x, 0 ≤ model β ν D C (v σ) x ∧ model β ν D C (v σ) x ≤ 3/2) :
    |read β D F a σ i - alignedMean β D (reading F a) * v σ i| ≤
      √(2*A + 3*B) * √(error β ν D C v σ) := by
  let f (x : Pattern 2 C) := reading F a (fillRegion C XY.aligned x) i
  let p := channel β ν D C σ
  let q := model β ν D C (v σ)
  have hf : Continuous f := (continuous_coord F a i).comp (continuous_fill C XY.aligned)
  have hr (τ : Ω) : f (LayerBridge.Exterior.read C τ) = reading F a τ i := by
    dsimp only [f]
    rw [reading_congr (τ := τ) (fun x hx => by
      simp [fillRegion, hF hx, LayerBridge.Exterior.read])]
  have hp : Continuous p := continuous_channel _ _ _ _ _
  have hq' : Continuous q := continuous_model _ _ _ _ _
  have hm : (∫ x, f x * q x ∂base ν C) = alignedMean β D (reading F a) * v σ i := by
    have hz : (∫ x, f x ∂base ν C) = 0 := by
      rw [base, integral_map (LayerBridge.Exterior.continuous_read _).measurable.aemeasurable
        hf.aestronglyMeasurable]
      simpa only [hr] using centered hν F a i
    have he (j : Fin 2) : (∫ x, f x * wire β ν D C x j ∂base ν C) =
        if j = i then alignedMean β D (reading F a) else 0 := by
      unfold base
      erw [integral_map (LayerBridge.Exterior.continuous_read _).measurable.aemeasurable
        (hf.mul (continuous_wire β ν D C j)).aestronglyMeasurable]
      simpa only [Pi.mul_apply, hr] using reading_matrix hμ hC hF a j i
    rw [model_integral _ _ _ _ _ hf, hz]
    simp [he, ite_mul]
  have hnorm (μ : Measure Ω) [IsFiniteMeasure μ] :
      (∫ τ, (reading F a τ i) ^ 2 ∂μ) ≤ ∫ τ, ‖reading F a τ‖ ^ 2 ∂μ := by
    refine integral_mono (((continuous_coord F a i).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (((continuous_reading F a).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (fun τ => ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (reading F a τ) i) 2
  have hf₂ : Continuous (fun x => f x ^ 2) := hf.pow 2
  have h₁ : (∫ x, f x ^ 2 * p x ∂base ν C) ≤ A := by
    unfold p
    rw [integral_channel hμ hC σ hf₂]
    simp only [hr]
    exact (hnorm (updateLaw β D σ).toMeasure).trans hA
  have h₂ : (∫ x, f x ^ 2 * q x ∂base ν C) ≤ 3/2*B := by
    have he : (∫ x, 3/2 * f x ^ 2 ∂base ν C) ≤ 3/2*B := by
      rw [integral_const_mul, base, integral_map
        (LayerBridge.Exterior.continuous_read _).measurable.aemeasurable hf₂.aestronglyMeasurable]
      simp only [hr]
      exact mul_le_mul_of_nonneg_left ((hnorm ν.toMeasure).trans hB) (by norm_num)
    refine (integral_mono (((hf.pow 2).mul hq').integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_const.mul (hf.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun x => ?_)).trans he
    change f x ^ 2 * q x ≤ 3/2 * f x ^ 2
    rw [mul_comm (3/2)]
    exact mul_le_mul_of_nonneg_left (hq x).2 (sq_nonneg _)
  have h := loss_test_square hp hq' hf (fun x => (channel_pos _ _ _ _ _ x).le)
    (fun x => (hq x).1) (B := 2*A + 3*B) (by linarith only [h₁, h₂])
  rw [hm, integral_channel hμ hC σ hf] at h
  simpa only [hr, read, error, p, q] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Mean
end
