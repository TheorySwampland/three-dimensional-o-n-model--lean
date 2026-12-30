module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Mirror
import Mathlib.Tactic.Ring

/-! The normalized weight of the finite cube realizes the true
marginals of each free thermal row.
Split the finite Boltzmann factor into reflected halves at
the actual row coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open InformationTheory StatisticalMechanics PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Equator.Prior.Volume (Weight Config haar reference_eq)

variable (β : ℝ)
variable {n : ℕ} {S : Finset Site}

def total (n : ℕ) : ℝ := ∫ η, weight β (box n) 0 η ∂reference 2 (box n)

theorem total_pos (n : ℕ) : 0 < total β n := partition_pos β (box n) 0

/-- Normalized Boltzmann weight of the free cube. -/
def cube (n : ℕ) : Weight where
  f σ := weight β (box n) 0 (read (box n) σ) / total β n
  continuous := ((continuous_weight (N := 2) β (box n) 0).comp (continuous_read _)).div_const _
  pos _ := div_pos (Real.exp_pos _) (total_pos β n)
  one := by
    have h := integral_map (μ := haar) (continuous_read (N := 2) (box n)).measurable.aemeasurable
      (f := weight β (box n) 0) (continuous_weight β (box n) 0).aestronglyMeasurable
    rw [reference_eq] at h
    rw [integral_div,← h]
    exact div_self (total_pos β n).ne'

theorem cube_fits (h : S ⊆ box n) : (cube β n).Fits (sample β n) S := by
  intro E hE
  have hf := (continuous_fill (N := 2) (box n) XY.aligned).measurable
  have hs := (continuous_read (N := 2) S).measurable
  have hb := (continuous_read (N := 2) (box n)).measurable
  have hm := hf (hs hE)
  have hw := (continuous_weight (N := 2) β (box n) 0).div_const (total β n)
  have hq (η : Pattern 2 (box n)) : 0 < weight β (box n) 0 η / total β n :=
    div_pos (Real.exp_pos _) (total_pos β n)
  have hp : read (N := 2) (box n) ⁻¹' (fillRegion (box n) XY.aligned ⁻¹' (read S ⁻¹' E)) =
      read S ⁻¹' E := by
    ext σ
    have he : read S (fillRegion (box n) XY.aligned (read (box n) σ)) = read S σ := by
      funext i
      exact dite_eq_left (h i.property)
    change read S (fillRegion (box n) XY.aligned (read (box n) σ)) ∈ E ↔ _
    rw [he]
    rfl
  rw [sample,XY.freeLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply hf (hs hE)]
  change ((reference 2 (box n)).withDensity (fun η =>
    ENNReal.ofReal (weight β (box n) 0 η / total β n)) _).toReal = _
  rw [withDensity_apply _ hm,← ofReal_integral_eq_lintegral_ofReal
    ((hw.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn)
    (.of_forall fun η => (hq η).le),ENNReal.toReal_ofReal (integral_nonneg fun η => (hq η).le),
    ← reference_eq,setIntegral_map hm hw.aestronglyMeasurable hb.aemeasurable,hp]
  rfl

theorem cube_integral (h : S ⊆ box n) {F : Config → ℝ} (hf : Continuous F)
    (hd : DependsOn F (S : Set Site)) : (∫ σ, F σ ∂(sample β n).toMeasure) = (cube β n).expect F :=
  (cube_fits β h).integral hf hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read)
open scoped InnerProductSpace
open Equator.Prior.Volume (Weight Config reflect inner bond share foldBond foldBond_foldBond
  foldBond_mem bond_fold share_add)

variable (β : ℝ)
variable {n : ℕ} {x : Site} {e : Site × Fin 3} {σ τ : Config}

theorem weight_inner (n : ℕ) (σ : Config) : weight β (box n) 0 (read (box n) σ) =
    Real.exp (β * ∑ e ∈ inner n, bond σ e) := by
  rw [weight]
  refine congrArg (fun r => Real.exp (β * r)) ?_
  rw [Equator.Prior.Volume.inner,Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h₁ : e.1 ∈ box n
  · by_cases h₂ : target e ∈ box n
    · rw [ite_eq_left ⟨h₁,h₂⟩]
      simp only [dite_eq_left h₁,dite_eq_left (show e.1 + Pi.single e.2 1 ∈ box n from h₂)]
      rfl
    rw [ite_eq_right (fun h => h₂ h.2)]
    simp only [dite_eq_right (show e.1 + Pi.single e.2 1 ∉ box n from h₂),Pi.zero_apply,
      inner_zero_right]
  rw [ite_eq_right (fun h => h₁ h.1)]
  simp only [dite_eq_right h₁,Pi.zero_apply,inner_zero_left]

/-- Weight of the closed upper half, with half of every bond in the plane. -/
def upper (n : ℕ) (σ : Config) : ℝ :=
  Real.exp (β * ∑ e ∈ inner n, share e * bond σ e)

theorem weight_upper (n : ℕ) (σ : Config) :
    weight β (box n) 0 (read (box n) σ) = upper β n σ * upper β n (reflect σ) := by
  rw [weight_inner β,upper,upper,← Real.exp_add,← mul_add]
  refine congrArg (fun r => Real.exp (β * r)) ?_
  have h : ∑ e ∈ inner n, share e * bond (reflect σ) e =
      ∑ e ∈ inner n, share (foldBond e) * bond σ e := by
    refine Finset.sum_nbij' foldBond foldBond (fun e => foldBond_mem) (fun e => foldBond_mem)
      (fun e _ => foldBond_foldBond e) (fun e _ => foldBond_foldBond e) fun e _ => ?_
    rw [foldBond_foldBond,bond_fold]
  rw [h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← add_mul,share_add,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end
