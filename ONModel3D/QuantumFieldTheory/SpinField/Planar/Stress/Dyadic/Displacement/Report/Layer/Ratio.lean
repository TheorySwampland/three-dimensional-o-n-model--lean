module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Density
import all ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.StatisticalMechanics.LayerChain.Marginal

/-!
# Removing a finite block from the conditioning region

Integrate out the complement of the observed block inside the larger
region. The conditional density for this complement cancels in the ratio.
Continuity and full support give the identity at every configuration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B U V : Finset Site}

private theorem join_read (h : Disjoint B V) (σ : SpinConfiguration 2) :
    joinPattern h (read B σ) (read V σ) = read (B ∪ V) σ := by
  funext x
  rcases Finset.mem_union.mp x.property with hx | hx
  · exact join_left h _ _ hx _
  · exact join_right h _ _ hx _

private theorem fiber (h : Disjoint B V) (σ : SpinConfiguration 2) :
    density (B ∪ V) σ / density V σ =
      ∫ η : Pattern 2 V, conditionalDensity betaChi (B ∪ V) σ
        (joinPattern h (read B σ) η) ∂reference 2 V := by
  let b := fun x => (σ x).val
  obtain ⟨c, hc⟩ := factor_weight betaChi h b σ (fun _ _ _ => rfl) (read B σ)
  simp only [b, read_own] at hc
  unfold density conditionalDensity
  rw [← join_read h σ]
  simp only [hc]
  rw [integral_div, integral_mul_const]
  have hw : 0 < ONModel3D.weight betaChi V b (read V σ) := Real.exp_pos _
  have h₁ := partition_pos betaChi V b
  have h₂ := partition_pos betaChi (B ∪ V) b
  dsimp only [b] at *
  field_simp

private theorem fiber_fill (h : Disjoint B V) (σ : SpinConfiguration 2) (ξ : Pattern 2 B) :
    density (B ∪ V) (fillRegion B σ ξ) / density V (fillRegion B σ ξ) =
      ∫ η : Pattern 2 V, conditionalDensity betaChi (B ∪ V) σ
        (joinPattern h ξ η) ∂reference 2 V := by
  rw [fiber h, fill_read]
  simp only [conditionalDensity, weight_fill, fill_of_subset (Finset.subset_union_left (s₂ := V))]

private theorem fiber_test (h : Disjoint B V) (σ : SpinConfiguration 2)
    (F : C(Pattern 2 B, ℝ)) :
    (∫ ξ, F ξ * (density (B ∪ V) (fillRegion B σ ξ) / density V (fillRegion B σ ξ))
      ∂reference 2 B) =
      ∫ τ, observe F τ ∂(updateLaw betaChi (B ∪ V) σ).toMeasure := by
  let U := B ∪ V
  let G (ζ : Pattern 2 (B ∪ V)) :=
    observe F (fillRegion (B ∪ V) σ ζ) * conditionalDensity betaChi (B ∪ V) σ ζ
  have hG : Continuous G :=
    ((observe F).continuous.comp (continuous_fill _ _)).mul
      ((continuous_conditionalDensity 2 (B ∪ V)).comp
        ((continuous_const (y := (betaChi,σ))).prodMk continuous_id))
  have he : (∫ τ, observe F τ ∂(updateLaw betaChi U σ).toMeasure) =
      ∫ ζ, G ζ ∂reference 2 (B ∪ V) := by
    rw [integral_updateLaw]
    simp only [U, G, resample, finiteExpectation, conditionalDensity, ← mul_div_assoc, integral_div]
  rw [he, split_integral h (hG.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [fiber_fill h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η => ?_)
  have hi : read B (fillRegion (B ∪ V) σ (joinPattern h ξ η)) = ξ := by
    funext x
    dsimp only [LayerBridge.Exterior.read]
    rw [fillRegion, dite_eq_left (Finset.mem_union_left V x.property)]
    exact join_left h ξ η x.property _
  exact congrArg (· * _) (congrArg F hi.symm)

private theorem ratio_union (h : Disjoint B V) (σ : SpinConfiguration 2) :
    density (B ∪ V) σ / density V σ =
      windowDensity 2 B (betaChi, updateLaw betaChi (B ∪ V) σ) (read B σ) := by
  let Q (ξ : Pattern 2 B) :=
    density (B ∪ V) (fillRegion B σ ξ) / density V (fillRegion B σ ξ)
  have hQ : Continuous Q :=
    ((continuous_density _).comp (continuous_fill _ _)).div
      ((continuous_density _).comp (continuous_fill _ _)) (fun _ => (density_pos _ _).ne')
  have : (reference 2 B).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : ↥B => sphereLaw 2)
  have hw := (LayerBridge.Exterior.updates_kernel betaChi
    (Finset.subset_union_left (s₁ := B) (s₂ := V)) σ).window
  have he := LayerChain.eq_of_density_tests (reference 2 B) hQ
    (windowDensity 2 B (betaChi, updateLaw betaChi (B ∪ V) σ)).continuous
    (fun F => (fiber_test h σ F).trans (integral_windowDensity hw F))
  simpa only [Q, read_own] using congrFun he (read B σ)

theorem density_ratio (h : B ⊆ U) (σ : SpinConfiguration 2) :
    density U σ / density (U \ B) σ =
      windowDensity 2 B (betaChi, updateLaw betaChi U σ) (read B σ) := by
  simpa only [Finset.union_sdiff_of_subset h] using
    ratio_union (B := B) (V := U \ B) (by exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi) σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
