module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAverage
import Mathlib.Topology.TietzeExtension

/-! The finite planar sign average transferred to the circle coordinates
of the two hidden spin components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

variable {V : Type}

def coords (z : V → Circle) : (V → ℝ) × (V → ℝ) :=
  (XY.re ∘ z,XY.im ∘ z)

theorem continuous_coords : Continuous (coords (V := V)) :=
  (continuous_pi fun i => XY.continuous_re.comp (continuous_apply i)).prodMk
    (continuous_pi fun i => XY.continuous_im.comp (continuous_apply i))

theorem coords_injective : Function.Injective (coords (V := V)) := by
  intro z w h
  exact funext fun i => Circle.ext (Complex.ext (congrFun (congrArg Prod.fst h) i)
    (congrFun (congrArg Prod.snd h) i))

theorem coords_points (η : V → Spin 2) :
    coords (XY.points V η) = planarCoords η := by
  have he (x : V) : (η x).val.ofLp =
      ![XY.re (XY.point (η x)),XY.im (XY.point (η x))] := by
    have h := Complex.orthonormalBasisOneI_repr_apply (XY.complexCoord (η x).val)
    exact (congrArg (fun v : SpinSpace 2 => v.ofLp)
      (XY.complexCoord.symm_apply_apply (η x).val).symm).trans h
  exact Prod.ext (funext fun i => (congrFun (he i) 0).symm)
    (funext fun i => (congrFun (he i) 1).symm)

theorem signed_sq (t : V → I) (b : V → Bool) (x : V) :
    signedCoordinate t b x ^ 2 = (t x).val := by
  rw [signedCoordinate,mul_pow,radius,Real.sq_sqrt (t x).property.1]
  cases h : b x <;> simp [sign]

def direction (t : V → I) (b c : V → Bool) (x : V) : Circle :=
  ⟨Complex.mk (signedCoordinate t b x) (signedCoordinate (otherBlock t) c x),by
    change Complex.mk (signedCoordinate t b x) (signedCoordinate (otherBlock t) c x) ∈
      Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      Complex.sq_norm,Complex.normSq_apply]
    simp only [← sq,signed_sq,otherBlock,Function.comp_apply]
    change (t x).val + (1 - (t x).val) = (1 : ℝ)^2
    ring⟩

theorem coords_direction (t : V → I) (b c : V → Bool) :
    coords (direction t b c) = signedPair t b c := rfl

theorem continuous_direction (b c : V → Bool) : Continuous (fun t => direction t b c) := by
  apply (continuous_coords.isClosedEmbedding coords_injective).isInducing.continuous_iff.mpr
  exact continuous_signedPair b c

theorem integral_direction [Fintype V] [DecidableEq V] {F : (V → Circle) → ℝ}
    (hf : Continuous F) :
    signCount V * (∫ z, F z ∂XY.product V) =
      ∫ t, ∑ b, ∑ c, F (direction t b c) ∂Measure.pi fun _ => amplitudePrior := by
  obtain ⟨H,hH⟩ := ContinuousMap.exists_extension
    (continuous_coords.isClosedEmbedding coords_injective) (⟨F,hf⟩ : C(V → Circle,ℝ))
  have he (z : V → Circle) : H (coords z) = F z := ContinuousMap.congr_fun hH z
  have h := integral_planar_average H.continuous
  rw [← (XY.points_preserving V).integral_comp (XY.points V).measurableEmbedding F]
  simpa only [← coords_points,← coords_direction,he] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
