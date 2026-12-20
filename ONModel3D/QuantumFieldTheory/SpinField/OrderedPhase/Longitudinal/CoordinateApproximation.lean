module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockApproximation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveTest
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ApproximateTest

/-! Approximation in the finite-dimensional coordinate space of a fixed
partition. The smoothing is chosen before the scale tends to infinity.
See longitudinal-zero/proof.md, line 33 and sparse.md, lines 74–87. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Longitudinal.Sparse

open StatisticalMechanics.PhaseDiagram PolynomialField
open Critical (RealTest)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P Q : Spin N → ℝ} {j : ℕ}

def observedVector (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Spin N → ℝ) (n j : ℕ) (σ : SpinConfiguration N) : EuclideanSpace ℝ (Cell j) :=
  cellCoordinates n j (cellSignal n P (∫ τ, P (τ 0) ∂ν.toMeasure) σ)

theorem continuous_observedVector (ν : ProbabilityMeasure (SpinConfiguration N))
    (hP : Continuous P) (n j : ℕ) : Continuous (observedVector ν P n j) :=
  (cellCoordinates n j).continuous_of_finiteDimensional.comp (continuous_cellSignal n hP _)

def coordinateWeight (j : ℕ) := (Real.sqrt ((2:ℝ)^j))^3

def smoothVector (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Spin N → ℝ) (g : Cell j → RealTest) (n : ℕ) (σ : SpinConfiguration N) :
    EuclideanSpace ℝ (Cell j) :=
  coordinateWeight j • WithLp.toLp 2 (fun b => scalarSample ν P (dyadicScale n) (g b) σ)

theorem continuous_smoothVector (ν : ProbabilityMeasure (SpinConfiguration N))
    (hP : DegreeLE 4 P) (g : Cell j → RealTest) (n : ℕ) :
    Continuous (smoothVector ν P g n) :=
  (continuous_const (y := coordinateWeight j)).smul ((PiLp.continuous_toLp 2 (fun _ : Cell j => ℝ)).comp
    (continuous_pi fun b => continuous_scalarSample ν hP (dyadicScale n) (g b)))

theorem exists_approximate_coordinates (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hP : DegreeLE 4 P) (j : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ g : Cell j → RealTest, ∀ᶠ n in atTop, (∫ σ,
      ‖observedVector ν P n j σ - smoothVector ν P g n σ‖^2 ∂ν.toMeasure) ≤ d := by
  have hc : 0 < (Fintype.card (Cell j) : ℝ) := by rw [card_cell]; positivity
  have hw : 0 < coordinateWeight j := by unfold coordinateWeight; positivity
  let δ := d / ((Fintype.card (Cell j) : ℝ) * coordinateWeight j ^ 2)
  have hδ : 0 < δ := by unfold δ; positivity
  choose g _ hg using fun b : Cell j => exists_block_approximation he hβ hP.isPolynomial j b hδ
  refine ⟨g,?_⟩
  filter_upwards [eventually_ge_atTop j, eventually_all.mpr hg] with n hn hng
  let X (b : Cell j) (σ : SpinConfiguration N) :=
    blockSample ν P n j b σ - scalarSample ν P (dyadicScale n) (g b) σ
  have heq (σ : SpinConfiguration N) :
      ‖observedVector ν P n j σ - smoothVector ν P g n σ‖^2 =
        ∑ b, coordinateWeight j^2 * (X b σ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (cellCoordinates n j _ b - coordinateWeight j *
      scalarSample ν P (dyadicScale n) (g b) σ)^2 = _
    rw [cellCoordinates_signal ν P hn]
    unfold X coordinateWeight
    rw [← mul_sub,mul_pow]
  have hi (b : Cell j) : Integrable (fun σ => coordinateWeight j^2 * X b σ^2) ν.toMeasure :=
    (((continuous_blockSample ν hP.isPolynomial.continuous n j b).sub
      (continuous_scalarSample ν hP (dyadicScale n) (g b))).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _) |>.const_mul _
  simp_rw [heq]
  rw [integral_finsetSum _ (fun b _ => hi b)]
  refine (Finset.sum_le_sum (g := fun _ => coordinateWeight j^2 * δ) fun b _ => ?_).trans_eq ?_
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hng b) (sq_nonneg _)
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    exact mul_div_cancel₀ _ (by positivity)

theorem tendsto_observed_test (hN : 4 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} (hw : HasWave (encode N) ν W)
    (hQ : DegreeLE 4 Q) (hP : DegreeLE 4 P) (ho : ⟪W Q,W P⟫_ℝ = 0)
    {K : NNReal} {H : EuclideanSpace ℝ (Cell j) → ℝ} (hH : ∀ x, |H x| ≤ 1)
    (hK : LipschitzWith K H) :
    Tendsto (fun n => ∫ σ, fullSample ν Q n σ * H (observedVector ν P n j σ) ∂ν.toMeasure)
      atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := exists_full_moment_bound he hβ hQ.isPolynomial
  have hb n := continuous_fullSample ν hQ.isPolynomial.continuous n
  have hz n := continuous_observedVector ν hP.isPolynomial.continuous n j
  refine tendsto_integral_mul_test_of_approx ν.toMeasure hH hK (fun n => (hb n).measurable)
    (fun n => (hz n).measurable) (C := C) (Eventually.of_forall fun n =>
      ⟨((hb n).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _),(hC n).1⟩) ?_
  intro d hd
  obtain ⟨f,_,hf⟩ := exists_full_approximation he hβ hQ.isPolynomial hd
  obtain ⟨g,hg⟩ := exists_approximate_coordinates he hβ hP j hd
  have hb' n := continuous_scalarSample ν hQ (dyadicScale n) f
  have hz' n := continuous_smoothVector ν hP g n
  refine ⟨_,_,fun n => (hb' n).measurable,fun n => (hz' n).measurable,?_,?_⟩
  · filter_upwards [hf,hg] with n hfn hgn
    exact ⟨(((hb n).sub (hb' n)).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _),
      (((hz n).sub (hz' n)).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _),hfn,hgn⟩
  · exact tendsto_smooth_reading hN hβ he hw hQ hP ho f g
      (H := fun x => H (coordinateWeight j • x))
      (hK.continuous.comp ((continuous_const (y := coordinateWeight j)).smul
        (continuous_id' (X := EuclideanSpace ℝ (Cell j))))) (fun _ => hH _)

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
