module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Discard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same exceptional set controls the first absolute moment on every individual leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

variable (t : WordJet.Table) {B e W : ℝ}


theorem single (hB : 1 ≤ B) (hs : Subword t.atoms t.q t.legs (fun o i => |coeff 0 (t.leg o i).f|) B)
    (hp : ∑ x ∈ discarded t k r C₀ δ, t.q x ≤ e^4)
    {i : t.I} (hi : i ∈ t.legs) :
    ∑ x ∈ t.atoms, t.q x * |coeff 0 (cut t k r C₀ δ x i) - coeff 0 (t.leg x i).f| ≤ e^2 * B := by
  have hi' : {i} ⊆ t.legs := singleton_subset_iff.mpr hi
  have hz : ∑ x ∈ t.atoms, t.q x * |coeff 0 (t.leg x i).f|^2 ≤ B^2 := by
    simpa only [prod_singleton,card_singleton,pow_one] using hs _ hi'
  have ht : discarded t k r C₀ δ ⊆ t.atoms := filter_subset _ _
  have hm : ∑ x ∈ discarded t k r C₀ δ, t.q x ≤ (e^2)^2 := by rwa [← pow_mul]
  have hb := first_moment (Z := fun x => |coeff 0 (t.leg x i).f|) (zero_le_one.trans hB)
    (sq_nonneg e) (fun _ hx => t.q_nonneg _ (ht hx)) hm (restrict_square ht t.q_nonneg hz)
  refine le_trans ?_ hb
  rw [discarded,sum_filter]
  refine sum_le_sum fun x hx => ?_
  by_cases h : cut t k r C₀ δ x i = (t.leg x i).f
  · rw [h,sub_self,abs_zero,mul_zero]
    split
    · exact mul_nonneg (t.q_nonneg _ hx) (abs_nonneg _)
    exact le_rfl
  have hu : cut t k r C₀ δ x i = 0 := either.resolve_left h
  rw [ite_eq_left (show ∃ i ∈ t.legs, clip k r C₀ δ (t.leg x i).f ≠ (t.leg x i).f
    from ⟨i,hi,h⟩),hu,map_zero,zero_sub,abs_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
