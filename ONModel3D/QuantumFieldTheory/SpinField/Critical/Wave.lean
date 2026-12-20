module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Fourier probes with angular frequency ξ. The limit uses the product
Lebesgue measure on Point 2. Transport to Euclidean space only to apply
Fourier inversion to a nonzero Schwartz window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation FourierTransform
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology InnerProductSpace

def planeWave (ξ x : Point 2) : ℂ :=
  Complex.exp ((↑(∑ i, ξ i * x i) : ℂ) * Complex.I)

theorem norm_planeWave (ξ x : Point 2) : ‖planeWave ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_planeWave (ξ : Point 2) : Continuous (planeWave ξ) := by
  unfold planeWave
  fun_prop

theorem continuous_planeWave_left (x : Point 2) : Continuous fun ξ => planeWave ξ x := by
  unfold planeWave
  fun_prop

def windowTransform (f : RealTest) (ξ : Point 2) : ℂ :=
  ∫ x, planeWave ξ x * (f x : ℂ)

def sampledTransform (b : Spacing) (f : RealTest) (ξ : Point 2) : ℂ :=
  ∑' z : Site, b.val ^ 3 • (planeWave ξ (latticePoint b.val z) *
    (f (latticePoint b.val z) : ℂ))

theorem tendsto_sampledTransform {a : ℕ → Spacing} (ha : Vanishing a)
    (f : RealTest) (ξ : Point 2) :
    Tendsto (fun j => sampledTransform (a j) f ξ) atTop (𝓝 (windowTransform f ξ)) := by
  apply tendsto_grid ha _ f
  · intro x
    rw [norm_mul,norm_planeWave,one_mul,Complex.norm_real]
  · exact (continuous_planeWave ξ).mul (Complex.continuous_ofReal.comp f.continuous)

private def euclideanWindow (f : RealTest) : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv (Fin 3) ℝ)
    (f.postcompCLM Complex.ofRealCLM)

private theorem euclideanWindow_apply (f : RealTest) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanWindow f x = (f x.ofLp : ℂ) := rfl

private theorem fourier_window (f : RealTest) (w : EuclideanSpace ℝ (Fin 3)) :
    (𝓕 (euclideanWindow f)) w = windowTransform f ((-2*Real.pi) • w.ofLp) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', windowTransform]
  have h : MeasurableEmbedding (@WithLp.ofLp 2 (Fin 3 → ℝ)) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.measurableEmbedding
  rw [← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp h]
  apply integral_congr_ae
  filter_upwards with x
  simp only [euclideanWindow_apply, smul_eq_mul, planeWave, Pi.smul_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Finset.mul_sum, mul_assoc]

theorem continuous_windowTransform (f : RealTest) : Continuous (windowTransform f) := by
  let p (ξ : Point 2) := WithLp.toLp 2 ((-2*Real.pi)⁻¹ • ξ)
  have hp : Continuous p := by
    unfold p
    fun_prop
  have hc : (-2*Real.pi) ≠ 0 := by have := Real.pi_pos; positivity
  let G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := 𝓕 (euclideanWindow f)
  have he : windowTransform f = G ∘ p := by
    funext ξ
    rw [Function.comp_apply]
    unfold G
    rw [fourier_window]
    change windowTransform f ξ = windowTransform f ((-2*Real.pi) • ((-2*Real.pi)⁻¹ • ξ))
    rw [smul_inv_smul₀ hc]
  rw [he]
  exact G.continuous.comp hp

theorem exists_windowTransform_ne_zero {f : RealTest} (hf : f ≠ 0) :
    ∃ ξ, windowTransform f ξ ≠ 0 := by
  by_contra! h
  have hz : 𝓕 (euclideanWindow f) = 0 :=
    SchwartzMap.ext fun w => (fourier_window f w).trans (h _)
  have he : euclideanWindow f = 0 := by
    rw [← fourierInv_fourier_eq (F := SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
      (euclideanWindow f), hz]
    simp
  apply hf
  ext x
  have hx := congrArg (fun g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ =>
    g (WithLp.toLp 2 x)) he
  simpa [euclideanWindow_apply] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
