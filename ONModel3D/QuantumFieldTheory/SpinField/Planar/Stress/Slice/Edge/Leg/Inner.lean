module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Conclusion

/-! # Vanishing of the innermost magnetic center contribution -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

open Slice

/-- Uniform cancellation for every shell at most a fixed multiple of the
physical splitting scale. The mesh and shell index may vary together. -/
theorem magneticSplit_center_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in (atBot : Filter Spacing), ∀ j : ℕ,
      2 * shellSize j ≤ d * t.val → |Leg.centerIntegral K Δ B t f A j| < ε := by
  have hγ : 3 < (1:ℝ)*(6 - 4*Δ) := by linarith only [h.upper]
  obtain ⟨C,η,_,hη,hb⟩ := magneticSplit_center_approx_bound hν hS h B hf hA hd hγ le_rfl
  choose E he hu using Leg.Inner.radial_small hν hS h B hf hA hd
  have hp := tendsto_spacing_zero.rpow_const (p := η) (Or.inr hη.le)
  rw [Real.zero_rpow hη.ne'] at hp
  have ht := (hp.const_mul C).add (tendsto_finsetSum Finset.univ fun k _ => he k)
  simp only [mul_zero, Finset.sum_const_zero, zero_add] at ht
  intro ε hε
  filter_upwards [hb, eventually_all.mpr hu, ht.eventually_lt_const hε] with t hb' hu' ht' j hj
  have ha := hb' j (by simpa only [Real.rpow_one] using hj)
  have hs := (Finset.abs_sum_le_sum_abs
    (fun k => Leg.radialIntegral K Δ B t f A j k) Finset.univ).trans
      (Finset.sum_le_sum fun k _ => hu' k j hj)
  exact ((sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add ha hs)).trans_lt ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
