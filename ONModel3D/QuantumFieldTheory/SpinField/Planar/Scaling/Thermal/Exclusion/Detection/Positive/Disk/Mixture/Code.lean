module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Envelope

/-! A channel reconstructed from finite bins has an envelope
whose integral is at most the number of bins, independently of the
size of the output space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

variable {Y I : Type*} [MeasurableSpace Y] {ν : Measure Y} [Fintype I]

namespace Channel

/-- A finite set of bin probabilities on the spin space and an
output density for each bin. -/
structure Code (ν : Measure Y) (I : Type*) where
  bin : I → Report
  output : I → Y → ℝ
  nonneg : ∀ i, 0 ≤ᵐ[ν] output i
  integrable : ∀ i, Integrable (output i) ν
  normalized : ∀ i, (∫ y, output i y ∂ν) ≤ 1

namespace Code

variable (b : Code ν I)

def kernel (y : Y) (σ : Angle) : ℝ := ∑ i, b.output i y * (b.bin i).value σ

def height (y : Y) : ℝ := ∑ i, b.output i y

theorem bound :
    ∀ᵐ y ∂ν, 0 ≤ b.height y ∧ ∀ᵐ σ ∂vacuum, b.kernel y σ ≤ b.height y := by
  filter_upwards [ae_all_iff.mpr b.nonneg] with y hy
  refine ⟨Finset.sum_nonneg fun i _ => hy i,?_⟩
  filter_upwards [ae_all_iff.mpr fun i => (b.bin i).bound] with σ hσ
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hy i) (hσ i)

theorem height_integrable : Integrable b.height ν :=
  integrable_finsetSum _ (fun i _ => b.integrable i)

theorem budget : (∫ y, b.height y ∂ν) ≤ Fintype.card I := by
  unfold height
  rw [integral_finsetSum _ (fun i _ => b.integrable i)]
  exact (Finset.sum_le_sum (fun i _ => b.normalized i)).trans_eq (by simp)

theorem kernel_integrable [SFinite ν] : Integrable (uncurry b.kernel) (ν.prod vacuum) :=
  integrable_finsetSum _ fun i _ => (b.integrable i).mul_prod (b.bin i).integrable

theorem fiber_integrable (y : Y) : Integrable (b.kernel y) vacuum :=
  integrable_finsetSum _ fun i _ => (b.bin i).integrable.const_mul _

end Code
end Channel
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
