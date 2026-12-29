module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Cover
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Nested horizontal plates and a two-dimensional choice of centers
whose coordinate distance from a fixed site is at most the input radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open Finset
open Critical (mem_box_norm)
open StatisticalMechanics.PhaseDiagram.Pressure
open StatisticalMechanics.PhaseDiagram.Decay.Far (sub_mem_box)

variable {s t r : ℕ} {u v z : Site}

theorem plate_symm (h : u ∈ plate t z) : z ∈ plate t u := by
  obtain ⟨hb,he⟩ := mem_plate.mp h
  refine mem_plate.mpr ⟨mem_box_norm.mpr ?_,he.symm⟩
  rw [norm_sub_rev]
  exact mem_box_norm.mp hb

theorem plate_trans (hu : u ∈ plate s z) (hv : v ∈ plate t u) :
    v ∈ plate (s+t) z := by
  obtain ⟨hb,he⟩ := mem_plate.mp (plate_symm hu)
  obtain ⟨hc,hf⟩ := mem_plate.mp hv
  have hd := sub_mem_box hc hb
  rw [show v-u-(z-u) = v-z by abel,show 3*t+3*s = 3*(s+t) by omega] at hd
  exact mem_plate.mpr ⟨hd,hf.trans he.symm⟩

/-- A quadrant of side length t+1 supplies enough centers of distance
at most t from the chosen site, all at the same lattice height. -/
theorem exists_centers (t : ℕ) (u : Site) :
    ∃ C : Finset Site, (t:ℝ)^2 ≤ C.card ∧ ∀ c ∈ C, c-u ∈ box t ∧ c 0 = u 0 := by
  let I := Icc (0:ℤ) (t:ℤ)
  let f (p : ℤ × ℤ) : Site := u + ![0,p.1,p.2]
  have hf : Function.Injective f := by
    intro a b h
    have h₁ : u 1 + a.1 = u 1 + b.1 := congrFun h 1
    have h₂ : u 2 + a.2 = u 2 + b.2 := congrFun h 2
    exact Prod.ext (add_left_cancel h₁) (add_left_cancel h₂)
  let C := (I ×ˢ I).map ⟨f,hf⟩
  refine ⟨C,?_,?_⟩
  · have hI : I.card = t+1 := by
      dsimp [I]
      rw [Int.card_Icc]
      omega
    rw [show C.card = (I ×ˢ I).card from card_map _,card_product,hI,Nat.cast_mul,pow_two]
    exact_mod_cast (show t*t ≤ (t+1)*(t+1) from Nat.mul_le_mul (Nat.le_succ t) (Nat.le_succ t))
  intro c hc
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hc
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  have h₁' := mem_Icc.mp h₁
  have h₂' := mem_Icc.mp h₂
  refine ⟨(box_mem_iff _ _).mpr fun i => ?_,?_⟩
  · fin_cases i
    · change -(t:ℤ) ≤ u 0 + 0 - u 0 ∧ u 0 + 0 - u 0 ≤ t
      omega
    · change -(t:ℤ) ≤ u 1 + p.1 - u 1 ∧ u 1 + p.1 - u 1 ≤ t
      exact ⟨by omega,by omega⟩
    · change -(t:ℤ) ≤ u 2 + p.2 - u 2 ∧ u 2 + p.2 - u 2 ≤ t
      exact ⟨by omega,by omega⟩
  exact add_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
