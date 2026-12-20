module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.SmoothedLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Equicontinuity
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.PairMotion
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.FramesHankel
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.GridLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.AngularRigidity

/-! A centered scalar covariance is invariant under all proper spatial
rotations. Small cubic-invariant bumps preserve the three mirror
inequalities. The delayed spectra give a continuous version off the
origin, and quarter-turn periodicity makes each angular chart constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Rotation

open Critical (RealTest)

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (planeRotation planeRotation_orthogonal)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {μ : FieldLaw N} {R : ℕ → Scale} {b : SpinSpace N} {C : Point 2 → ℝ} {B : ℝ}

theorem Represents.delayedSpectra (h : Represents μ b C)
    (hr : IsReflectionPositiveState ν.toMeasure)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (hs : Stationary (fieldPair μ b)) (hC : LocallyIntegrable C volume)
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, ‖C x‖ ≤ B / ‖x‖)
    (r : ℕ → ℝ) (hp : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0)) :
    DelayedSpectra (fun n => smoothed (fieldPair μ b) (r n) (hp n)) (2 * B) := by
  intro i d hd
  have h₈ : Tendsto (fun n => 8 * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 8
  filter_upwards [h₈.eventually (ge_mem_nhds hd)] with n hn
  have hc := (isUnitBumpAt_cubicBump (r n) (hp n)).hasCompactSupport
  obtain ⟨σ,hσ,hm,hp'⟩ := exists_cone_spectrum (continuous_smear h hC _ hc)
    (bounded_smear hs (fun k g => (hl.2 k g).1) _) i d
    (smoothed_axis_hankel hs i (mirrorPositive_axis hr hl b i) (hp n) hn)
    (fun j hij => smoothed_plus_hankel hs i j hij
      (mirrorPositive_negativeDiagonal hr hl b i j hij) (hp n) hn)
    (fun j hij => smoothed_minus_hankel hs i j hij
      (mirrorPositive_diagonal hr hl b i j hij) (hp n) hn)
  refine ⟨σ,hσ,hm.le.trans ?_,hp'⟩
  have he : ‖d • axis i‖ = d := by simp [axis,norm_smul,Pi.norm_single,Real.norm_of_nonneg hd.le]
  have hle := h.smoothed_bound hB hb (hp n) (show 4 * r n ≤ ‖d • axis i‖ by
    rw [he]
    linarith)
  rw [he] at hle
  exact (Real.le_norm_self _).trans hle

theorem exists_isotropic_kernel (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (b : SpinSpace N) :
    ∃ G : Point 2 → ℝ, Represents μ b G ∧ (∀ x, x ≠ 0 → ContinuousAt G x) ∧
      ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 → Q.det = 1 →
        ∀ x, G (Q.mulVec x) = G x := by
  obtain ⟨B,C,hB,hC,hb,h⟩ := exists_displacement_kernel hr hR hl b
  let r : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hp (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := stationary_of_limit he hβ hR hl b
  have hc := cubic_of_limit hr hl b
  have hd := h.delayedSpectra hr hl hs hC hB.le hb r hp ht
  have hu := hd.equicontinuous (by positivity) (fun n => smoothed_neg hc _ (hp n))
  obtain ⟨G,hG,hcont,hlim⟩ := exists_continuous_version (h.smoothed_limit hC r hp ht) hu
  refine ⟨G,h.congr_ae hG,hcont,(hd.packetLimit (by positivity) hlim).angularCharts.rotation ?_⟩
  intro i j hij x
  by_cases hx : x = 0
  · simp [hx]
  let Q := planeRotation i j (Real.pi / 2)
  have hne : Q.mulVec x ≠ 0 := by
    intro hzero
    have hQ : Q.transpose * Q = 1 := planeRotation_orthogonal hij _
    have hz := congrArg Q.transpose.mulVec hzero
    rw [Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec,Matrix.mulVec_zero] at hz
    exact hx hz
  exact tendsto_nhds_unique_of_eventuallyEq (hlim _ hne) (hlim _ hx)
    (Eventually.of_forall fun n => smoothed_quarter hc _ (hp n) i j hij x)

theorem rotationalVariance (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (b : SpinSpace N) : Spectral.RotationalVariance μ b := by
  obtain ⟨_,h,_,hi⟩ := exists_isotropic_kernel he hβ hr hR hl b
  exact h.rotationalVariance hi

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
