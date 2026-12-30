module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Layer.Window
import all ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.StatisticalMechanics.LayerChain.Marginal
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! Densities and increments of one layer record, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Layer

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement Stress.Fixed.Construction.Displacement.Report Stress.Fixed.Construction.Displacement.Report.Layer

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B U V : Finset Site}

private theorem join_read (h : Disjoint B V) (σ : SpinConfiguration 2) :
    joinPattern h (LayerBridge.Exterior.read B σ) (LayerBridge.Exterior.read V σ) = LayerBridge.Exterior.read (B ∪ V) σ := by
  funext x
  rcases Finset.mem_union.mp x.property with hx | hx
  · exact join_left h _ _ hx _
  · exact join_right h _ _ hx _

private theorem fiber (h : Disjoint B V) (σ : SpinConfiguration 2) :
    density β (B ∪ V) σ / density β V σ =
      ∫ η : Pattern 2 V, conditionalDensity β (B ∪ V) σ
        (joinPattern h (LayerBridge.Exterior.read B σ) η) ∂reference 2 V := by
  let b := fun x => (σ x).val
  obtain ⟨c, hc⟩ := factor_weight β h b σ (fun _ _ _ => rfl) (LayerBridge.Exterior.read B σ)
  simp only [b, read_own] at hc
  unfold density conditionalDensity
  rw [← join_read h σ]
  simp only [hc]
  rw [integral_div, integral_mul_const]
  have hw : 0 < ONModel3D.weight β V b (LayerBridge.Exterior.read V σ) := Real.exp_pos _
  have h₁ := partition_pos β V b
  have h₂ := partition_pos β (B ∪ V) b
  dsimp only [b] at *
  field_simp

private theorem fiber_fill (h : Disjoint B V) (σ : SpinConfiguration 2) (ξ : Pattern 2 B) :
    density β (B ∪ V) (fillRegion B σ ξ) / density β V (fillRegion B σ ξ) =
      ∫ η : Pattern 2 V, conditionalDensity β (B ∪ V) σ
        (joinPattern h ξ η) ∂reference 2 V := by
  rw [fiber h, fill_read]
  simp only [conditionalDensity, weight_fill, fill_of_subset (Finset.subset_union_left (s₂ := V))]

private theorem fiber_test (h : Disjoint B V) (σ : SpinConfiguration 2)
    (F : C(Pattern 2 B, ℝ)) :
    (∫ ξ, F ξ * (density β (B ∪ V) (fillRegion B σ ξ) / density β V (fillRegion B σ ξ))
      ∂reference 2 B) =
      ∫ τ, observe F τ ∂(updateLaw β (B ∪ V) σ).toMeasure := by
  let U := B ∪ V
  let G (ζ : Pattern 2 (B ∪ V)) :=
    observe F (fillRegion (B ∪ V) σ ζ) * conditionalDensity β (B ∪ V) σ ζ
  have hG : Continuous G :=
    ((observe F).continuous.comp (continuous_fill _ _)).mul
      ((continuous_conditionalDensity 2 (B ∪ V)).comp
        ((continuous_const (y := (β,σ))).prodMk continuous_id))
  have he : (∫ τ, observe F τ ∂(updateLaw β U σ).toMeasure) =
      ∫ ζ, G ζ ∂reference 2 (B ∪ V) := by
    rw [integral_updateLaw]
    simp only [U, G, resample, finiteExpectation, conditionalDensity, ← mul_div_assoc, integral_div]
  rw [he, split_integral h (hG.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [fiber_fill h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η => ?_)
  have hi : LayerBridge.Exterior.read B (fillRegion (B ∪ V) σ (joinPattern h ξ η)) = ξ := by
    funext x
    dsimp only [LayerBridge.Exterior.read]
    rw [fillRegion, dite_eq_left (Finset.mem_union_left V x.property)]
    exact join_left h ξ η x.property _
  exact congrArg (· * _) (congrArg F hi.symm)

private theorem ratio_union (h : Disjoint B V) (σ : SpinConfiguration 2) :
    density β (B ∪ V) σ / density β V σ =
      windowDensity 2 B (β, updateLaw β (B ∪ V) σ) (LayerBridge.Exterior.read B σ) := by
  let Q (ξ : Pattern 2 B) :=
    density β (B ∪ V) (fillRegion B σ ξ) / density β V (fillRegion B σ ξ)
  have hQ : Continuous Q :=
    ((continuous_density _).comp (continuous_fill _ _)).div
      ((continuous_density _).comp (continuous_fill _ _)) (fun _ => (density_pos _ _).ne')
  have : (reference 2 B).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : ↥B => sphereLaw 2)
  have hw := (LayerBridge.Exterior.updates_kernel β
    (Finset.subset_union_left (s₁ := B) (s₂ := V)) σ).window
  have he := LayerChain.eq_of_density_tests (reference 2 B) hQ
    (windowDensity 2 B (β, updateLaw β (B ∪ V) σ)).continuous
    (fun F => (fiber_test h σ F).trans (integral_windowDensity hw F))
  simpa only [Q, read_own] using congrFun he (LayerBridge.Exterior.read B σ)

theorem density_ratio (h : B ⊆ U) (σ : SpinConfiguration 2) :
    density β U σ / density β (U \ B) σ =
      windowDensity 2 B (β, updateLaw β U σ) (LayerBridge.Exterior.read B σ) := by
  simpa only [Finset.union_sdiff_of_subset h] using
    ratio_union (B := B) (V := U \ B) (by exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi) σ

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology

namespace Ramp
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B U V W J P Q : Finset Site}

private theorem local_density (h : neighborhood V ⊆ W) (σ τ : SpinConfiguration 2) :
    density β V (fillRegion W σ (LayerBridge.Exterior.read W τ)) = density β V τ := by
  have he (i : Site) (hi : i ∈ neighborhood V) :
      fillRegion W σ (LayerBridge.Exterior.read W τ) i = τ i := by
    simp [fillRegion, LayerBridge.Exterior.read, h hi]
  have hr : LayerBridge.Exterior.read V (fillRegion W σ (LayerBridge.Exterior.read W τ)) = LayerBridge.Exterior.read V τ :=
    funext fun i => he i.val (subset_neighborhood V i.property)
  have hw := funext (PhaseDiagram.weight_eq_of_neighborhood he β)
  simp only [density, hr, conditionalDensity, hw]

private theorem factor (hj : J ⊆ W) (h : neighborhood (W \ J) ⊆ W)
    (σ τ : SpinConfiguration 2) :
    conditionalDensity β W σ (LayerBridge.Exterior.read W τ) =
      windowDensity 2 J (β, updateLaw β W σ) (LayerBridge.Exterior.read J τ) * density β (W \ J) τ := by
  have he : LayerBridge.Exterior.read J (fillRegion W σ (LayerBridge.Exterior.read W τ)) = LayerBridge.Exterior.read J τ := by
    funext i
    simp [LayerBridge.Exterior.read, fillRegion, hj i.property]
  have hd := (density_ratio (β := β)) hj (fillRegion W σ (LayerBridge.Exterior.read W τ))
  rw [density_fill, local_density h, update_fill (Finset.Subset.refl W), he] at hd
  exact (div_eq_iff (density_pos _ _).ne').mp hd

end Ramp

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Layer
end
