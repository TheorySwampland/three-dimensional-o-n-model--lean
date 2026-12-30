module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Projection.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Scale.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Algebra

/-! Pair a local thermal observable with separated window products through one wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff
open Stress (position)
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common.Stokes (pairing probe kernel windowBox grid factor)
open Selection.Network.Eliminate.Origin.Cap.Law (Spread half_floor)
open Selection.Observation.Estimate.Discrete.Common.Stokes (reportBox)

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C A ρ : ℝ}

theorem Sequence.paired (r : Sequence S Q) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop,
      let n := r.n i
      let L := ⌊ρ*n⌋₊
      ∀ {x : Fin m → Site} {R : Finset Site}, Spread L x R → ∀ a ∈ R, ∀ X : Observable,
        Continuous X → DependsOn X (box (reportBox n A h) : Set Site) → ∀ l : Fin m → Fin 2,
        |pairing (XY.freeState (r.b i)) X a (probe (fun _ => r.z i) n h l x)| ≤
          D * Volume.prediction (r.b i) X L := by
  obtain ⟨B,hB,hent⟩ := Read.entry_bound (S := S) hg hη hc hC hρ hu
  obtain ⟨K,hK,hs⟩ := Read.prediction_state
  obtain ⟨E,hE,he⟩ := coefficient_bound
  have hk := zero_lt_one.trans_le hK
  refine ⟨E^m * ((1+B)^m * K),by positivity,?_⟩
  filter_upwards [radii hA hρ 1] with h hr
  filter_upwards [r.fine.eventually hr,r.fine.eventually (half_floor hρ),
    hent Q _ _ _ r.real] with i ⟨s,hr₀,hfit,_⟩ hn hi
  intro n L x R hx a ha X hX hd l
  have hL : 1 ≤ L := by unfold L n; omega
  have hLρ : (mesh (r.n i)).val * (L-1 : ℕ) ≤ ρ := by
    rw [mesh_val (r.lattice i),inv_mul_le_iff₀ (Nat.cast_pos.mpr (r.lattice i)),mul_comm]
    exact (Nat.cast_le.mpr (Nat.sub_le L 1)).trans (Nat.floor_le (by positivity))
  have hdep := hd.mono (Finset.coe_subset.mpr
    (Cut.box_subset (show reportBox n A h ≤ L-1 by unfold L n; omega)))
  have hw := hs (r.b i) X L hL hX hdep
  have hℓ := (by norm_num : (1:ℝ) ≤ 4).trans s.length
  have hpred := Volume.prediction_nonneg (r.b i) X L
  rw [pairing_eq _ _ hX s.positive s.spacing hℓ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v ∈ grid m n h, |coefficient n h v| *
        ((1+B)^m * (K * Volume.prediction (r.b i) X L)) := by
      refine Finset.sum_le_sum fun v hv => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hap := apart_grid s hn.2 hfit hx ha hv
      exact (hi m l _ hap _ hLρ X hX hdep).trans
        (mul_le_mul (pow_le_pow_left₀ hB (le_add_of_nonneg_left zero_le_one) m)
          hw (integral_nonneg fun _ => abs_nonneg _) (by positivity))
    _ ≤ E^m * ((1+B)^m * (K * Volume.prediction (r.b i) X L)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (he n s.positive h s.spacing hℓ m) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
