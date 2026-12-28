module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! Convergence of the reflected two-polynomial moment for any
pair of finite representatives. Only the dimension-three rescaling
matters for this limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} [Fintype ι] [Fintype κ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Insertion.Radial (Space)

namespace Table

variable {A : Table ι} {B : Table κ} {p : ℝ}
    {u v : Space (magneticExtension K) Δ}

theorem Represents.tendsto (ha : A.Represents (magneticExtension K) Δ p u)
    (hl : MagneticLaw μ K Δ) (hp : 3 < p) :
    Tendsto (fun r => vector (magneticExtension K) Δ (A.approx Δ r 0)) atBot (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : 0 < p-3 := sub_pos.mpr hp
  have ht := tendsto_spacing_zero.rpow_const (p := p-3) (Or.inr he.le)
  rw [Real.zero_rpow he.ne'] at ht
  have hd := ht.mul_const ‖vector (magneticExtension K) Δ A - u‖
  rw [zero_mul] at hd
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hd
  filter_upwards [eventually_le_atBot (⟨1, zero_lt_one⟩ : Spacing)] with r hr
  exact ha.radial hl (by linarith) (r := r) hr

theorem pair_limit (hl : MagneticLaw μ K Δ) (hp : 3 < p)
    (ha : A.Represents (magneticExtension K) Δ p u)
    (hb : B.Represents (magneticExtension K) Δ p v) :
    Tendsto (fun r => ∫ φ, (A.approx Δ r 0).value φ *
      ((B.approx Δ r 0).invert Δ).value φ ∂μ.toMeasure)
      atBot (𝓝 ⟪v,u⟫_ℝ) := by
  refine ((hb.tendsto hl hp).inner (ha.tendsto hl hp)).congr' ?_
  filter_upwards [eventually_le_atBot (⟨1, zero_lt_one⟩ : Spacing)] with r hr
  have hv : r.val ≤ 1 := hr
  rw [gram hl.moments hl.represents hl.conformal (hb.valid.origin Δ hv) (ha.valid.origin Δ hv)]
  exact integral_congr_ae (.of_forall fun φ => mul_comm _ _)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
