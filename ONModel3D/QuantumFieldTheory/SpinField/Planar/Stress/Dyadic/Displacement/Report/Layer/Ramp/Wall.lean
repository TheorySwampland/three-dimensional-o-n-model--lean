module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Increment
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-!
# Replacing the exterior by a finite record

A finite record containing the outer boundary of a region already
fixes its conditional law. This yields an exact identity between
the mean conditional divergence and four finite marginal entropies.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology


namespace Ramp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B U V W J P Q : Finset Site}

theorem neighbors (h : U ⊆ V) : neighborhood U ⊆ neighborhood V :=
  Finset.union_subset_union h (Finset.union_subset_union
    (Finset.image_mono _ (incident_mono h)) (Finset.image_mono _ (incident_mono h)))

private theorem local_density (h : neighborhood V ⊆ W) (σ τ : SpinConfiguration 2) :
    density V (fillRegion W σ (read W τ)) = density V τ := by
  have he (i : Site) (hi : i ∈ neighborhood V) :
      fillRegion W σ (read W τ) i = τ i := by
    simp [fillRegion, LayerBridge.Exterior.read, h hi]
  have hr : read V (fillRegion W σ (read W τ)) = read V τ :=
    funext fun i => he i.val (subset_neighborhood V i.property)
  have hw := funext (PhaseDiagram.weight_eq_of_neighborhood he betaChi)
  simp only [density, hr, conditionalDensity, hw]

private theorem factor (hj : J ⊆ W) (h : neighborhood (W \ J) ⊆ W)
    (σ τ : SpinConfiguration 2) :
    conditionalDensity betaChi W σ (read W τ) =
      windowDensity 2 J (betaChi, updateLaw betaChi W σ) (read J τ) * density (W \ J) τ := by
  have he : read J (fillRegion W σ (read W τ)) = read J τ := by
    funext i
    simp [LayerBridge.Exterior.read, fillRegion, hj i.property]
  have hd := density_ratio hj (fillRegion W σ (read W τ))
  rw [density_fill, local_density h, update_fill (Finset.Subset.refl W), he] at hd
  exact (div_eq_iff (density_pos _ _).ne').mp hd

theorem marginal (hν : IsFreeBoundaryState betaChi ν) (hj : J ⊆ W)
    (h : neighborhood (W \ J) ⊆ W) (τ : SpinConfiguration 2) :
    windowDensity 2 W (betaChi, ν) (read W τ) =
      windowDensity 2 J (betaChi, ν) (read J τ) * density (W \ J) τ := by
  have hu := LayerBridge.Surface.inRegion_of_gibbs (free_isGibbs hν) W W (Finset.Subset.refl W)
  have hc : Continuous fun σ => conditionalDensity betaChi J σ (read J τ) :=
    (continuous_conditionalDensity 2 J).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  rw [windowDensity_apply, windowDensity_apply,
    hu.integral (hc.integrable_of_hasCompactSupport (.of_compactSpace _)), ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun σ => factor hj h σ τ)

theorem entropy (hν : IsFreeBoundaryState betaChi ν) (hj : J ⊆ W)
    (h : neighborhood (W \ J) ⊆ W) :
    marginalEntropy ν W = marginalEntropy ν J + E ν (W \ J) := by
  have hc : Continuous fun σ => Real.log (windowDensity 2 J (betaChi, ν) (read J σ)) :=
    ((windowDensity 2 J _).continuous.comp (LayerBridge.Exterior.continuous_read J)).log
      fun _ => (windowDensity_pos _ _ _).ne'
  rw [marginalEntropy, marginalEntropy, E, ← neg_add,
    ← integral_add (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_log_density _).integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [marginal hν hj h, Real.log_mul (windowDensity_pos _ _ _).ne' (density_pos _ _).ne']

theorem price_cmi (hν : IsFreeBoundaryState betaChi ν)
    (hp : P ⊆ U) (hu : U ⊆ V) (hj : Disjoint V J) (h : neighborhood V ⊆ V ∪ J) :
    price ν P U V = cmi ν J P (V \ U) := by
  have base (D : Finset Site) (h₁ : J ⊆ D) (h₂ : D ⊆ V ∪ J) :
      marginalEntropy ν (V ∪ J) = marginalEntropy ν D + E ν ((V ∪ J) \ D) := by
    have hd : (V ∪ J) \ D ⊆ V := by
      intro x hx
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp ha).resolve_right fun hx => hb (h₁ hx)
    exact entropy hν h₂ ((neighbors hd).trans h)
  have hj' : ∀ x ∈ V, x ∉ J := Finset.disjoint_left.mp hj
  have h₀ := base J (Finset.Subset.refl J) Finset.subset_union_right
  have h₁ := base (J ∪ P) Finset.subset_union_left (by grind)
  have h₂ := base (J ∪ (V \ U)) Finset.subset_union_left (by grind)
  have h₃ := base ((J ∪ P) ∪ (V \ U)) (by grind) (by grind)
  rw [show (V ∪ J) \ J = V by ext; grind] at h₀
  rw [show (V ∪ J) \ (J ∪ P) = V \ P by ext; grind] at h₁
  rw [show (V ∪ J) \ (J ∪ (V \ U)) = U by ext; grind] at h₂
  rw [show (V ∪ J) \ ((J ∪ P) ∪ (V \ U)) = U \ P by ext; grind] at h₃
  rw [price_eq hν hp hu, cmi]
  linarith only [h₀, h₁, h₂, h₃]

end Ramp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
