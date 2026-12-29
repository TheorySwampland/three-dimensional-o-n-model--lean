module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Weight
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Normalized tangent sums of covariant vectors converge in
pairing. Summing the normal layers before the limit retains the
finite triangular energy estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Finset

open Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def row (M : ℕ) (F : Tangent → E) := (M:ℝ)⁻¹ • ∑ y ∈ square M, F y

theorem area {F G : Tangent → E} {c : Tangent → ℝ} (hc : Summable c)
    (h : ∀ x y, ⟪F x,G y⟫ = c (x-y)) :
    Tendsto (fun M => ⟪row M F,row M G⟫) atTop (𝓝 (∑' y, c y)) := by
  refine (average hc).congr fun M => ?_
  rw [row,row,real_inner_smul_left,real_inner_smul_right,sum_inner,length,← inv_pow,sq,mul_assoc]
  simp only [inner_sum,h]

theorem energy_area {F : ℤ → Tangent → E} {f : ℤ → Tangent → ℝ}
    (h : ∀ m n x y, ⟪F m x,F n y⟫ = f (m-n) (x-y))
    (hz : HasSum (fun m => ∑' y, f m y) 0)
    (hs : Summable (fun m : ℤ => (m:ℝ)^2 * |∑' y, f m y|))
    (hf : ∀ m, Summable (f m)) :
    ∃ C ≥ (0:ℝ), ∀ L : ℕ, 0 < L → ∀ᶠ M in atTop,
      ‖∑ m ∈ support L, weight L m • row M (F m)‖^2 ≤ C / (L:ℝ) := by
  obtain ⟨C,hC,he⟩ := energy hz hs
  refine ⟨C+1,add_nonneg hC zero_le_one,fun L hL => ?_⟩
  have ht := tendsto_finsetSum (support L) fun m _ =>
    tendsto_finsetSum (support L) fun n _ =>
      (area (hf (m-n)) (h m n)).const_mul (weight L m * weight L n)
  have hu := (he L hL).trans_lt (div_lt_div_of_pos_right (lt_add_one C)
    (show 0 < (L:ℝ) by exact_mod_cast hL))
  filter_upwards [ht.eventually (gt_mem_nhds hu)] with M hM
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left]
  simpa only [real_inner_smul_right,mul_assoc] using hM.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
