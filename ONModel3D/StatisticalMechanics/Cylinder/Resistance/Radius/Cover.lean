module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Drag
import Mathlib.Tactic

/-! Deleting a loop cannot decrease a path's product of squared radii.
A bound on all simple routes therefore propagates across an arbitrary
first step, including a loop or a step that revisits the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius

open Finset Sign

variable {I : Type} [DecidableEq I] {E : I → I → Prop} {U T : Finset I}
    {x : I → ℝ} {b h : ℝ} {i k : I}

def Covers (E : I → I → Prop) (U T : Finset I) (h : ℝ) (x : I → ℝ) (i : I) (b : ℝ) : Prop :=
  h ≤ b ∧ ∀ j ∈ T, ∀ V ⊆ U, Sign.Route E i j V → Sign.weight x V ≤ b

omit [DecidableEq I] in
private theorem weight_abs (x : I → ℝ) (V : Finset I) : Sign.weight |x| V = Sign.weight x V := by
  simp [Sign.weight,Pi.abs_apply,sq_abs]

theorem Covers.step (hc : Covers E U T h x i b)
    (hx : ∀ j, |x j| ≤ 1) (hi : i ∈ U) (hk : E i k)
    {j : I} (hj : j ∈ T) {V : Finset I} (hv : V ⊆ U) (q : Sign.Route E k j V) :
    x i ^ 2 * Sign.weight x V ≤ b := by
  obtain ⟨W,hw,w⟩ := q.prepend hk
  have hu : Sign.weight x (insert i V) ≤ Sign.weight x W := by
    rw [← weight_abs x,← weight_abs x W]
    exact weight_anti (abs_nonneg _) (show |x| ≤ 1 from hx) hw
  refine le_trans ?_ (hu.trans (hc.2 j hj W (hw.trans (insert_subset hi hv)) w))
  by_cases he : i ∈ V
  · rw [insert_eq_of_mem he]
    exact mul_le_of_le_one_left (weight_nonneg _ _)
      (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2)
  rw [Sign.weight,Sign.weight,prod_insert he]

theorem Covers.next (hc : Covers E U T h x i b)
    (hx : ∀ j, |x j| ≤ 1) (hi : i ∈ U) (hk : E i k) (hh : 0 < h) (hp : 0 < x i^2) :
    Covers E U T h x k (b / x i^2) := by
  refine ⟨(le_div_iff₀ hp).mpr ?_,fun j hj V hv q => (le_div_iff₀ hp).mpr ?_⟩
  · exact (mul_le_of_le_one_right hh.le
      (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2)).trans hc.1
  rw [mul_comm]
  exact hc.step hx hi hk hj hv q

theorem Covers.last (hc : Covers E U T h x i b)
    (hx : ∀ j, |x j| ≤ 1) (hi : i ∈ U) (hk : E i k) (ht : k ∈ T) : x i^2 ≤ b := by
  simpa only [Sign.weight,prod_empty,mul_one] using
    hc.step hx hi hk ht (empty_subset _) (Sign.Route.here k)

theorem maximum (E : I → I → Prop) (U T : Finset I) (h : ℝ) (x : I → ℝ) (i : I) :
    Covers E U T h x i h ∨ ∃ j ∈ T, ∃ V ⊆ U, Sign.Route E i j V ∧
      Covers E U T h x i (Sign.weight x V) := by
  classical
  by_cases hm : ∀ j ∈ T, ∀ V ⊆ U, Sign.Route E i j V → Sign.weight x V ≤ h
  · exact Or.inl ⟨le_rfl,hm⟩
  push Not at hm
  obtain ⟨j,hj,V,hv,hq,he⟩ := hm
  let R := U.powerset.filter (fun W => ∃ k ∈ T, Sign.Route E i k W)
  have hV : V ∈ R := mem_filter.mpr ⟨mem_powerset.mpr hv,j,hj,hq⟩
  obtain ⟨W,hw,hmax⟩ := exists_max_image R (Sign.weight x) ⟨_,hV⟩
  obtain ⟨hW,k,hk,hr⟩ := mem_filter.mp hw
  exact Or.inr ⟨k,hk,W,mem_powerset.mp hW,hr,he.le.trans (hmax _ hV),
    fun l hl Z hz hq' => hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hz,l,hl,hq'⟩)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius
end
