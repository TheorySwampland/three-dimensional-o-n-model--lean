module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # Positions of the lattice sites in a rotated frame

The planar part of a site is placed in the frame by the same sample as
the sites of the layer. Euclidean distances in the frame and maximum
distances on the lattice agree up to a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot
open Plane (layer place)
open Prior (flat)

variable {ω : Circle × ℂ} {x y o : Site} {r a e w K : ℝ} {n : ℕ}

/-- Position in the frame of the planar part of a site. -/
def spot (ω : Circle × ℂ) (x : Site) : ℂ := position ω ![x 1,x 2]

theorem spot_place (ω : Circle × ℂ) (i : Sweep.Site) : spot ω (place i) = position ω i := by
  unfold spot place
  congr 1
  ext k
  fin_cases k <;> rfl

theorem norm_spot (ω : Circle × ℂ) (x y : Site) :
    ‖spot ω x - spot ω y‖ = ‖embed (![x 1,x 2] - ![y 1,y 2])‖ := by
  rw [spot,spot,position,position,← map_sub,LinearIsometryEquiv.norm_map,add_sub_add_right_eq_sub,
    ← map_sub]

theorem coordinate_le (x y : Site) (i : Fin 3) : |(x i : ℝ) - y i| ≤ ‖x - y‖ := by
  have h := norm_le_pi_norm (x - y) i
  rwa [Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub] at h

theorem spot_le (ω : Circle × ℂ) (x y : Site) : ‖spot ω x - spot ω y‖ ≤ 2 * ‖x - y‖ := by
  rw [norm_spot]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h₁ := coordinate_le x y 1
  have h₂ := coordinate_le x y 2
  simp only [embed_re,embed_im,Pi.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_sub]
  linarith only [h₁,h₂]

theorem le_spot (ω : Circle × ℂ) (h : x 0 = y 0) : ‖x - y‖ ≤ ‖spot ω x - spot ω y‖ := by
  rw [norm_spot]
  have h₁ := Complex.abs_re_le_norm (embed (![x 1,x 2] - ![y 1,y 2]))
  have h₂ := Complex.abs_im_le_norm (embed (![x 1,x 2] - ![y 1,y 2]))
  simp only [embed_re,embed_im,Pi.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h₁ h₂
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply,Int.norm_eq_abs]
  fin_cases i
  · change |((x 0 - y 0 : ℤ) : ℝ)| ≤ _
    rw [h,sub_self,Int.cast_zero,abs_zero]
    exact norm_nonneg _
  · exact h₁
  exact h₂

theorem place_sub (i j : Sweep.Site) (ω : Circle × ℂ) :
    ‖place i - place j‖ ≤ ‖position ω i - position ω j‖ := by
  rw [← spot_place,← spot_place]
  exact le_spot ω rfl

theorem mem_cube {m : ℕ} : x ∈ move o (box m) ↔ ‖x - o‖ ≤ m := by
  obtain ⟨z,rfl⟩ := (Equiv.addLeft o).surjective x
  change o + z ∈ _ ↔ ‖o + z - o‖ ≤ _
  rw [mem_move,add_sub_cancel_left,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc,Int.norm_eq_abs,abs_le]
  exact forall_congr' fun i => and_congr (by exact_mod_cast Iff.rfl) (by exact_mod_cast Iff.rfl)

theorem mem_box {m : ℕ} : x ∈ box m ↔ ‖x‖ ≤ m := by
  have h := mem_cube (x := x) (o := 0) (m := m)
  rw [sub_zero] at h
  rw [← h,← zero_add x,mem_move,zero_add]

theorem flat_mem {A : Finset Sweep.Site} : x ∈ flat A ↔ ∃ i ∈ A, place i = x := Finset.mem_image

theorem flat_flat (A : Finset Sweep.Site) : Flat (flat A) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := flat_mem.mp hx
  rfl

theorem place_injective : Function.Injective place := by
  intro i j h
  ext k
  fin_cases k
  · exact congrFun h 1
  exact congrFun h 2

theorem place_mem {A : Finset Sweep.Site} {i : Sweep.Site} : place i ∈ flat A ↔ i ∈ A :=
  ⟨fun h => by obtain ⟨j,hj,he⟩ := flat_mem.mp h; exact place_injective he ▸ hj,
    Finset.mem_image_of_mem _⟩

theorem place_box {i : Sweep.Site} : place i ∈ box n ↔ i ∈ layer n := by
  simp only [box,layer,Fintype.mem_piFinset,Fin.forall_fin_succ,place]
  simp

theorem flat_box {A : Finset Sweep.Site} (h : A ⊆ layer n) : flat A ⊆ box n := fun _ hx => by
  obtain ⟨i,hi,rfl⟩ := flat_mem.mp hx
  exact place_box.mpr (h hi)

theorem lift (h : x 0 = 0) : place ![x 1,x 2] = x := by
  ext k
  fin_cases k
  · exact h.symm
  · rfl
  rfl

theorem prior_iff {z : ℂ} : z ∈ prior r a e ↔
    ‖z‖ < r ∧ e*r ≤ |z.re| ∧ r - a*r < |z.im| := by
  have hk : z ∈ keep r e ↔ ‖z‖ < r ∧ e*r ≤ |z.re| := by
    change (z ∈ D r ∧ z.re ≤ -(e*r)) ∨ (z ∈ D r ∧ e*r ≤ z.re) ↔ _
    rw [disk,le_abs]
    constructor
    · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
      · exact ⟨h₁,Or.inr (by linarith only [h₂])⟩
      exact ⟨h₁,Or.inl h₂⟩
    rintro ⟨h₁,h₂|h₂⟩
    · exact Or.inr ⟨h₁,h₂⟩
    exact Or.inl ⟨h₁,by linarith only [h₂]⟩
  change z ∈ keep r e ∧ z ∈ D r ∧ r - a*r < |z.im| ↔ _
  rw [hk,disk]
  tauto

/-- Sites of the layer whose position is bounded lie in one fixed cube. -/
theorem bounded (hω : ω.2 ∈ cell) (h : x 0 = 0) (hx : ‖spot ω x‖ ≤ K) : ‖x‖ ≤ K + 2 := by
  have h₁ := le_spot (y := 0) ω h
  have h₀ : ‖spot ω 0‖ ≤ 2 := by
    have he : (![(0 : Site) 1,(0 : Site) 2] : Sweep.Site) = 0 := by
      ext k
      fin_cases k <;> rfl
    rw [spot,he,position,map_zero,zero_add,LinearIsometryEquiv.norm_map]
    exact norm_le_two_of_mem_cell hω
  rw [sub_zero] at h₁
  linarith only [h₁,h₀,hx,norm_sub_le (spot ω x) (spot ω 0)]

theorem column_norm (hr : 0 ≤ r) (hw : w ≤ 1) {z : ℂ} (h : z ∈ Column w r) : ‖z‖ ≤ 3*r := by
  have := mul_le_mul_of_nonneg_right hw hr
  linarith only [Complex.norm_le_abs_re_add_abs_im z,h.1,h.2,this]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
