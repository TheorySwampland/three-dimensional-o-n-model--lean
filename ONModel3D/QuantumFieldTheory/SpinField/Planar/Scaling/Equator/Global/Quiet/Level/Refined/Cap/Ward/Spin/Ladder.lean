module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Casimir
public import StressTensor.Unitarity.Finite.Maximum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! On a Casimir eigenspace a maximal speed forces both raising
components to vanish. This determines the Casimir without assuming
that the action is irreducible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open StressTensor.Unitarity
open Stress.Visible.Spin (Turn)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {β t : ℝ} {x y : E}

private theorem above_zero (ht : 0 ≤ t)
    (hmax : ∀ v ∈ sector A β, ‖A.X v‖ ≤ t * ‖v‖)
    (hx : x ∈ sector A β) (hy : y ∈ sector A β)
    (h₁ : A.X x = (t+1) • y) (h₂ : A.X y = -((t+1) • x)) :
    x = 0 ∧ y = 0 := by
  have h := hmax x hx
  have k := hmax y hy
  have hpos : 0 ≤ t+1 := add_nonneg ht zero_le_one
  rw [h₁,norm_smul,Real.norm_of_nonneg hpos] at h
  rw [h₂,norm_neg,norm_smul,Real.norm_of_nonneg hpos] at k
  constructor <;> apply norm_eq_zero.mp <;> linarith only [h,k,norm_nonneg x,norm_nonneg y]

private theorem terminal (ht : 0 ≤ t)
    (hmax : ∀ v ∈ sector A β, ‖A.X v‖ ≤ t * ‖v‖)
    (hx : x ∈ sector A β) (hy : y ∈ sector A β) (hn : x ≠ 0)
    (h₁ : A.X x = t • y) (h₂ : A.X y = -(t • x)) :
    β = t*(t+1) := by
  have zx (w : E) : A.X (A.Z w) = A.Z (A.X w) - A.Y w := by rw [← A.ZX w]; abel
  have h₃ : A.X (A.Y x - A.Z y) = (t+1) • (A.Y y + A.Z x) := by
    rw [map_sub,sub_eq_iff_eq_add.mp (A.XY x),zx y,
      h₁,h₂,map_smul,map_neg,map_smul]
    module
  have h₄ : A.X (A.Y y + A.Z x) = -((t+1) • (A.Y x - A.Z y)) := by
    rw [map_add,sub_eq_iff_eq_add.mp (A.XY y),zx x,
      h₁,h₂,map_smul,map_neg,map_smul]
    module
  obtain ⟨he,hf⟩ := above_zero A ht hmax
    ((sector A β).sub_mem (sector_Y A hx) (sector_Z A hy))
    ((sector A β).add_mem (sector_Y A hy) (sector_Z A hx)) h₃ h₄
  apply smul_left_injective ℝ hn
  dsimp only
  rw [← (mem_sector A).mp hx,Angular.C,h₁,map_smul,
    sub_eq_zero.mp he,eq_neg_of_add_eq_zero_right hf,map_neg]
  have hz := A.YZ y
  rw [h₂] at hz
  rw [h₂,sub_eq_iff_eq_add.mp hz]
  module

private theorem companion (hx : x ∈ sector A β) (ht : t = ‖A.X x‖)
    (he : A.X (A.X x) = -(t^2) • x) :
    ∃ y ∈ sector A β, A.X x = t • y ∧ A.X y = -(t • x) := by
  by_cases hz : t = 0
  · have hm := norm_eq_zero.mp (ht.symm.trans hz)
    exact ⟨0,(sector A β).zero_mem,by rw [hz,zero_smul,hm],
      by rw [hz,map_zero,zero_smul,neg_zero]⟩
  refine ⟨t⁻¹ • A.X x,(sector A β).smul_mem _ (sector_X A hx),
    (smul_inv_smul₀ hz _).symm,?_⟩
  rw [map_smul,he,neg_smul,smul_neg,smul_smul,sq,inv_mul_cancel_left₀ hz]

theorem maximum [FiniteDimensional ℝ E] (hx : x ∈ sector A β) (hn : x ≠ 0) :
    ∃ u : E, ‖u‖ = 1 ∧ A.X (A.X u) = -(‖A.X u‖^2) • u ∧
      β = ‖A.X u‖*(‖A.X u‖+1) ∧ ∀ v ∈ sector A β, ‖A.X v‖ ≤ ‖A.X u‖ * ‖v‖ := by
  let : Nontrivial (sector A β) :=
    ⟨⟨⟨x,hx⟩,0,fun he => hn (congrArg Subtype.val he)⟩⟩
  obtain ⟨u,hu,hmax,he⟩ := exists_skew_max (generator A β) (generator_skew A)
  have h : A.X (A.X u.val) = -(‖A.X u.val‖^2) • u.val := congrArg Subtype.val he
  have hbound (v : E) (hv : v ∈ sector A β) : ‖A.X v‖ ≤ ‖A.X u.val‖ * ‖v‖ :=
    hmax ⟨v,hv⟩
  obtain ⟨v,hv,h₁,h₂⟩ := companion A u.property rfl h
  have hne : u.val ≠ 0 := norm_ne_zero_iff.mp (show ‖u.val‖ ≠ 0 from
    ne_of_eq_of_ne hu one_ne_zero)
  exact ⟨u.val,hu,h,terminal A (norm_nonneg _) hbound u.property hv hne h₁ h₂,hbound⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
