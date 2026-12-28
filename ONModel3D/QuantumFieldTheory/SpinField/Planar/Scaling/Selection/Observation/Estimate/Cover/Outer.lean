module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every tensor coefficient is either in an identical translated
inner stencil or in the outer cutoff. The intervening tensor vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement renaming step → unitStep

variable {n m H M : ℕ} {a : Spacing} {y z : Site}
    {x : Fin n → Site} {v : Flow n}

theorem hole_edge (a : Spacing) (m : ℕ) (i j : Fin 3) (z : Site) :
    |model a m (.inr (i,j)) z| ≤ 4 := by
  have hp : ‖z + unitStep i - z‖ ≤ 1 := by simpa using Contact.axis_norm i
  have hm : ‖z - unitStep i - z‖ ≤ 1 := by
    rw [show z - unitStep i - z = -unitStep i by abel,norm_neg]
    exact Contact.axis_norm i
  have ha : 0 < a.val := a.property
  rw [model,term,edge,abs_mul,abs_of_pos (by positivity : 0 < a.val⁻¹ / 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (step_product a m hp j) (step_product a m hm j))) (by positivity)).trans ?_
  field_simp
  norm_num

theorem hole_edge_zero (a : Spacing) (hm : 0 < m) (i j : Fin 3)
    (hz : z ∉ box (2*m+1)) : model a m (.inr (i,j)) z = 0 := by
  have h := Contact.cut_zero hm (show z ∉ box (2*m) from
    fun he => hz (box_le (Nat.le_succ _) he))
  obtain ⟨hp,hn⟩ := Contact.inactive hm hz i
  simp [model,term,edge,h,hp,hn]

theorem exterior (hm : 0 < m) (M : ℕ) (hy : ∀ i, y - x i ∉ box (2*m)) :
    cut m M x y = Contact.cut M y := by
  simp [cut,fun i => Contact.cut_zero hm (hy i)]

theorem exterior_eq (hm : 0 < m) (M : ℕ)
    (hy : ∀ i, y - x i ∉ box (2*m+1)) (i : Fin 3) :
    cut m M x y = Contact.cut M y ∧
    cut m M x (y + unitStep i) = Contact.cut M (y + unitStep i) ∧
    cut m M x (y - unitStep i) = Contact.cut M (y - unitStep i) := by
  refine ⟨exterior hm M (fun j h => hy j (box_le (Nat.le_succ _) h)),
    exterior hm M ?_,exterior hm M ?_⟩
  · intro j h
    exact hy j (by simpa only [add_sub_cancel_right] using shift_minus h i)
  · intro j h
    exact hy j (by simpa only [sub_add_cancel] using shift_plus h i)

namespace Layout

variable (p : Layout m H M x)
include p

theorem edge_middle (a : Spacing) (v : Fin 3 → Site → ℝ)
    (hy : ∀ i, y - x i ∉ box (2*m+1)) (hM : y ∈ box (M-1)) (i j : Fin 3) :
    edge a (cut m M x) v i j y = 0 := by
  have h₁ : M-1+1 ≤ M := by have := p.pos; omega
  have hp := box_le h₁ (Displacement.add_mem hM (Displacement.step_mem i))
  have hn : y - unitStep i ∈ box M :=
    box_le h₁ (Displacement.add_mem hM (Displacement.negative_mem i))
  obtain ⟨h₀,h₂,h₃⟩ := exterior_eq p.positive M hy i
  have he := h₀.trans (Contact.cut_one p.pos (box_le (Nat.sub_le ..) hM))
  exact edge_zero _ _ _ ((h₂.trans (Contact.cut_one p.pos hp)).trans he.symm)
    ((h₃.trans (Contact.cut_one p.pos hn)).trans he.symm) j

theorem edge_outer (hv : ∀ y, y ∉ box (M-2) → ∀ j, v x j y = 0) (a : Spacing)
    (hy : ∀ i, y - x i ∉ box (2*m+1)) (hM : y ∉ box (M-1)) (i j : Fin 3) :
    edge a (cut m M x) (v x) i j y = -model a M (.inr (i,j)) y := by
  have h₁ : M-2+1 ≤ M-1 := by have := p.wide; have := p.outer; omega
  have hp : y + unitStep i ∉ box (M-2) := fun he =>
    hM (box_le h₁ (by simpa only [add_neg_cancel_right] using
      Displacement.add_mem he (Displacement.negative_mem i)))
  have hn : y - unitStep i ∉ box (M-2) := fun he =>
    hM (box_le h₁ (by simpa only [sub_add_cancel] using
      Displacement.add_mem he (Displacement.step_mem i)))
  obtain ⟨h₀,h₂,h₃⟩ := exterior_eq p.positive M hy i
  rw [model,term,edge,edge,h₀,h₂,h₃]
  simp only [radial,hv _ hp,hv _ hn]
  ring

theorem edge_bound (hv : Plateau a H x (v x))
    (hf : ∀ y, y ∉ box (M-2) → ∀ j, v x j y = 0) (i j : Fin 3) (y : Site) :
    |edge a (cut m M x) (v x) i j y| ≤ 4 := by
  by_cases hy : ∀ l, y - x l ∉ box (2*m+1)
  · by_cases hM : y ∈ box (M-1)
    · rw [p.edge_middle a _ hy hM,abs_zero]
      norm_num
    rw [p.edge_outer hf a hy hM,abs_neg]
    exact hole_edge ..
  push Not at hy
  obtain ⟨l,hl⟩ := hy
  change |term a (cut m M x) (v x) (.inr (i,j)) y| ≤ _
  rw [p.translated hv (box_le (by have := p.room; omega) hl)]
  exact hole_edge ..

theorem edge_support (a : Spacing) (v : Fin 3 → Site → ℝ) (hn : 0 < n)
    {i j : Fin 3} (he : edge a (cut m M x) v i j y ≠ 0) :
    y - x (closest hn x y) ∈ box (2*m+1) ∨
      (M:ℝ)/2 ≤ ‖y - x (closest hn x y)‖ := by
  by_cases h : y - x (closest hn x y) ∈ box (2*m+1)
  · exact Or.inl h
  have hu : ∀ l, y - x l ∉ box (2*m+1) := fun l hl =>
    h (mem_box_norm.mpr ((closest_le hn x y l).trans (mem_box_norm.mp hl)))
  have hy : (↑(M-1:ℕ):ℝ) < ‖y‖ := lt_of_not_ge fun hz =>
    he (p.edge_middle a v hu (mem_box_norm.mpr hz) i j)
  rw [Nat.cast_sub p.pos,Nat.cast_one] at hy
  have hm : 4 ≤ (M:ℝ) := by exact_mod_cast (show 4 ≤ M by have := p.outer; have := p.wide; omega)
  have hq : 4 * (↑(M/4:ℕ):ℝ) ≤ M := by exact_mod_cast Nat.mul_div_le M 4
  right
  linarith only [hy,hm,hq,mem_box_norm.mp (p.center (closest hn x y)),
    norm_le_norm_add_norm_sub' y (x (closest hn x y))]

end Layout
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
