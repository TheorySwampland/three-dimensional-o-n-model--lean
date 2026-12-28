module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Eigen

/-!
# A real pair of vectors for a skew rotation

The ninety-degree turn on two copies changes a skew map into a
symmetric map. This supplies a weight without complexifying the space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Positive

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {B : Form W}

theorem skew_pair (h : Positive B) (T : Module.End ℝ W)
    (ht : ∀ x y, B (T x) y = -B x (T y)) [FiniteDimensional ℝ W] [Nontrivial W] :
    ∃ (t : ℝ) (x y : W), T x = t • y ∧ T y = -(t • x) ∧ (x ≠ 0 ∨ y ≠ 0) := by
  let F := LinearMap.fst ℝ W W
  let S := LinearMap.snd ℝ W W
  let b : Form (W × W) := B.compl₁₂ F F + B.compl₁₂ S S
  let D : Module.End ℝ (W × W) := (-(T.comp S)).prod (T.comp F)
  have he (x y : W × W) : b x y = B x.1 y.1 + B x.2 y.2 := rfl
  have hb : Positive b := by
    constructor
    · intro x y
      rw [he,he,h.symm x.1,h.symm x.2]
    intro x hx
    rw [he]
    by_cases hu : x.1 = 0
    · have hv : x.2 ≠ 0 := fun hv => hx (Prod.ext hu hv)
      exact add_pos_of_nonneg_of_pos (h.nonneg _) (h.pos _ hv)
    exact add_pos_of_pos_of_nonneg (h.pos _ hu) (h.nonneg _)
  have hd (x y : W × W) : b (D x) y = b x (D y) := by
    change B (-(T x.2)) y.1 + B (T x.1) y.2 = B x.1 (-(T y.2)) + B x.2 (T y.1)
    rw [map_neg,LinearMap.neg_apply,map_neg,ht,ht,neg_neg,add_comm]
  obtain ⟨t,x,hx,hdx⟩ := hb.exists_eigen D hd
  have h₁ : -(T x.2) = t • x.1 := congrArg Prod.fst hdx
  have h₂ : T x.1 = t • x.2 := congrArg Prod.snd hdx
  exact ⟨t,x.1,x.2,h₂,neg_eq_iff_eq_neg.mp h₁,or_iff_not_imp_left.mpr fun hx' hy =>
    hx (Prod.ext (not_not.mp hx') hy)⟩

end Positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
