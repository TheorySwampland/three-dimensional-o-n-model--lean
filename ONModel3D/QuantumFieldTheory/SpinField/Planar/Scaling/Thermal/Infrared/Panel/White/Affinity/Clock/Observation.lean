module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Marginal

/-! Project the conditional bond law before checking each new rim. The equality of the two readings holds for every spin input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open StatisticalMechanics PhaseDiagram MeasureTheory Finset
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Band (subtable)
open Exclusion.Delete.Single (continuous_likelihood likelihood_nonneg)
open Exclusion.Delete.Bond (cylinder)
open Length (in_band)
open Rewire (probability probability_nonneg)
open Scaling.Equator.Window.Ramp.Budget.Trial (Spatial.integrable)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock (Track Spins extend)
open Classical

namespace Clock

variable {A D U : Finset Site} (β : Length.Band)

def row (S : Finset (BondState A)) (σ : Spins) := ∑ u ∈ S, kernel β u σ

def mass (μ : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset (BondState A)) :=
  ∑ u ∈ S, probability β μ u

theorem row_continuous (S : Finset (BondState A)) : Continuous (row β S) :=
  continuous_finsetSum _ fun _ _ => continuous_likelihood _ _

theorem row_nonneg (S : Finset (BondState A)) (σ : Spins) : 0 ≤ row β S σ :=
  sum_nonneg fun _ _ => likelihood_nonneg (fun _ => (in_band β.property).1.le) _ _

theorem mass_integral (μ : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset (BondState A)) :
    mass β μ S = ∫ σ, row β S σ ∂μ.toMeasure :=
  (integral_finsetSum _ fun u _ => Spatial.integrable μ (continuous_likelihood _ u)).symm

theorem mass_nonneg (μ : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset (BondState A)) :
    0 ≤ mass β μ S :=
  sum_nonneg fun _ _ => probability_nonneg (in_band β.property).1.le _ _

theorem mass_le (μ : ProbabilityMeasure (SpinConfiguration 2)) {S T : Finset (BondState A)}
    (hst : S ⊆ T) : mass β μ S ≤ mass β μ T :=
  sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => probability_nonneg (in_band β.property).1.le _ _

private theorem row_event (S : Finset (BondState A)) (σ : Spins) :
    row β S σ = (Exclusion.Delete.Bond.kernel (fun _ => (β:ℝ)) σ).real
      (Exclusion.Delete.Bond.restrict A ⁻¹' (S : Set (BondState A))) := by
  let f := Exclusion.Delete.Bond.restrict A
  have he : f ⁻¹' (S : Set (BondState A)) = ⋃ u ∈ S, f ⁻¹' {u} := by
    ext u
    simp
  have hd : Set.PairwiseDisjoint ↑S (fun u => f ⁻¹' {u}) := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr fun w hu hv => huv
      ((show f w = u from hu).symm.trans (show f w = v from hv))
  rw [he,measureReal_biUnion_finset hd (fun u _ => (Exclusion.Delete.Bond.local_restrict {u}).measurable)]
  exact sum_congr rfl fun u _ => (cylinder (fun _ => (in_band β.property).1.le) σ u).symm

theorem row_all (A : Finset Site) : row β (univ : Finset (BondState A)) = fun _ => 1 := by
  funext σ
  rw [row_event]
  simp

theorem row_extend (h : A ⊆ D) (S : Finset (BondState A)) :
    row β (extend h S) = row β S := by
  funext σ
  rw [row_event,row_event]
  refine congrArg (Measure.real _) ?_
  ext w
  simp only [Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.extend,Set.mem_preimage,mem_coe,mem_filter,mem_univ,true_and]
  rfl

theorem mass_extend (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : A ⊆ D) (S : Finset (BondState A)) : mass β μ (extend h S) = mass β μ S := by
  rw [mass_integral,mass_integral,row_extend]

theorem split (t : Track U) (i : ℕ) :
    row β (t.live i) = row β (t.live (i+1)) + row β (t.hit i) := by
  rw [← row_extend β (t.nested i),Track.live,Track.hit]
  funext σ
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem hit_le (t : Track U) (μ : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) :
    mass β μ (t.hit i) ≤ mass β μ (t.live i) :=
  (mass_le β μ (filter_subset _ _)).trans_eq (mass_extend β μ (t.nested i) _)

end Clock

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
