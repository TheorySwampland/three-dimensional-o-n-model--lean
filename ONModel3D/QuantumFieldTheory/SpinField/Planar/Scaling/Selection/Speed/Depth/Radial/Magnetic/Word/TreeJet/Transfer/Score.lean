module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test

/-! Combine all private labels before changing the angular law. The bound is independent of the number of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r n : ℕ}
    {A : Type} [Fintype A] (Z : A → Observable)

def score (r : ℕ) (σ : SpinConfiguration 2) :=
  ∑ i, |gibbsAverage (box (r-1)) (Z i) σ|

theorem score_local (hr : 0 < r) (hrn : r ≤ n)
    (hm : ∀ i, Measurable (Z i)) (hs : ∀ i, DependsOn (Z i) (box r : Set Site)) :
    DependsOn (score Z r) (box n : Set Site) := by
  intro σ τ h
  refine Finset.sum_congr rfl fun i _ => congrArg abs ?_
  exact dependsOn_box_mono hrn ((wall_dependsOn hr (hm i) (hs i)).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)) h

variable (hm : ∀ i, Measurable (Z i)) (hb : ∀ σ, ∑ i, |Z i σ| ≤ 2)

include hm hb

theorem bounded (i : A) : IsBoundedObservable (Z i) :=
  ⟨hm i,2,fun σ => (Finset.single_le_sum (f := fun j => |Z j σ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hb σ)⟩

theorem score_measurable (r : ℕ) : Measurable (score Z r) :=
  Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp ((bounded Z hm hb i).gibbsAverage _).1

theorem score_bound (r : ℕ) (σ : SpinConfiguration 2) :
    score Z r σ ∈ Set.Icc (0:ℝ) 2 := by
  let μ := updateLaw betaChi (box (r-1)) σ
  have hi (i : A) (_ : i ∈ Finset.univ) := ((bounded Z hm hb i).integrable μ).abs
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  calc
    _ ≤ ∑ i, ∫ τ, |Z i τ| ∂μ.toMeasure :=
      Finset.sum_le_sum fun _ _ => abs_integral_le_integral_abs
    _ = ∫ τ, ∑ i, |Z i τ| ∂μ.toMeasure := (integral_finsetSum _ hi).symm
    _ ≤ ∫ _ : SpinConfiguration 2, (2:ℝ) ∂μ.toMeasure :=
      integral_mono (integrable_finsetSum _ hi) (integrable_const _) hb
    _ = 2 := by rw [integral_const,probReal_univ,one_smul]

theorem score_integral (μ : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) :
    (∫ σ, score Z r σ ∂μ.toMeasure) = ∑ i, wallReading μ (Z i) r :=
  integral_finsetSum _ fun i _ => (((bounded Z hm hb i).gibbsAverage _).integrable μ).abs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
