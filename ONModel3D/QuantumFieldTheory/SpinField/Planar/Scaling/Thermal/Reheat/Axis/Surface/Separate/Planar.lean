module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Area
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Area
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cover a planar region or the roof above it by a quadratic number
of cubes. The read sites and the target fit in two sheets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate

open StatisticalMechanics
open Equator.Plane (layer place)
open Equator.Prior (flat cmi)
open Equator.Prior.Square (cmi_eq blocks flat_disjoint cmi_swap)
open Equator.Rim.Separate (Room columns column_mem distance)
open Equator.Arm.Opening.Guard (cell cell_near mem_box mem_cube flat_mem flat_box place_mem shell mem_shell sheets)
open Surface.Square (Blocked)

variable {β : ℝ} {n k : ℕ} {l C : ℝ} {a : Site} {J P Q : Finset Site}
    {Z A B : Finset UniqueCFT.Entropy.Sweep.Site}

theorem grid (hb : Blocked β n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n)
    (hs : Equator.Prior.Sheet.Covered 2 1 (J ∪ P))
    (h₁ : Disjoint P J) (h₂ : Disjoint Q J)
    (hd : ∀ x ∈ P, ∀ y ∈ Q, 4*l < ‖x - y‖)
    (hw : ∀ x ∈ P, ‖x‖ + 16*l ≤ n)
    (ha : ∀ x ∈ P, ‖x - a‖ ≤ k*l)
    (ht : ∀ x ∈ P, |(x 0 : ℝ) - a 0| ≤ 18*l) :
    cmi (sample β n) J P Q ≤ (columns k).card * C := by
  have hl₀ := zero_lt_one.trans_le hl
  let c (x : Site) := cell l (x - a)
  rw [cmi_eq]
  refine blocks (Equator.Prior.entropy (sample β n)) J P Q (columns k) c hc h₁
    (fun x hx => column_mem hl₀ (ha x hx) (ht x hx)) ?_
  intro j _ I _ hi hdI hne
  obtain ⟨o, ho⟩ := hne
  obtain ⟨hoP, ho'⟩ := Finset.mem_filter.mp ho
  have hL := (Nat.ceil_lt_add_one hl₀.le).le
  have hL' : 1 ≤ ⌈l⌉₊ := Nat.one_le_ceil_iff.mpr hl₀
  have hpq : Disjoint P Q := Finset.disjoint_left.mpr fun x hx hy => by
    have h := hd x hx x hy
    rw [sub_self, norm_zero] at h
    linarith only [h, hl]
  rw [← cmi_eq]
  refine hb _ o hL' (fun x hx => mem_box.mpr ?_) I _ Q
    (hi.trans (Finset.union_subset hj hp)) (hs.mono hi) ?_ hq ?_ hdI ?_
  · have h := mem_cube.mp hx
    push_cast at h
    linarith only [h, hL, hl, hw o hoP, norm_sub_norm_le x o]
  · intro x hx
    obtain ⟨_, hx'⟩ := Finset.mem_filter.mp hx
    have h := cell_near hl₀ (show cell l (x - a) = cell l (o - a) from hx'.trans ho'.symm)
    rw [sub_sub_sub_cancel_right] at h
    exact mem_cube.mpr (h.trans (Nat.le_ceil _))
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h := mem_cube.mp hy
    push_cast at h
    rw [norm_sub_rev] at h
    linarith only [hL, hl, h, hd o hoP x hx]
  · exact Finset.disjoint_of_subset_right hi (Finset.disjoint_union_right.mpr ⟨h₂, hpq.symm⟩)

theorem planar (ha₀ : a 0 = 0) (hb : Blocked β n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n) (hb' : B ⊆ layer n)
    (haZ : Disjoint A Z) (hbZ : Disjoint B Z)
    (hA : Room n k l a (flat A))
    (hfar : ∀ y ∈ B, ∀ x ∈ A, 32*l ≤ |(y 0 : ℝ) - x 0| + |(y 1 : ℝ) - x 1|) :
    Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B) ≤ (columns k).card * C := by
  refine grid hb hc hl (flat_box hz) (flat_box ha) (flat_box hb')
    (sheets (n := n) (X := A) (ρ := 16*l) ?_)
    (flat_disjoint haZ) (flat_disjoint hbZ) ?_ (fun x h => (hA x h).1) (fun x h => (hA x h).2) ?_
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := flat_mem.mp hx
      exact Or.inl rfl
    obtain ⟨i, _, rfl⟩ := flat_mem.mp hx
    exact Or.inl rfl
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := flat_mem.mp hx
    obtain ⟨j, hj, rfl⟩ := flat_mem.mp hy
    exact distance (hfar j hj) hi hl

  · intro x hx
    obtain ⟨i, _, rfl⟩ := flat_mem.mp hx
    rw [ha₀]
    change |((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| ≤ _
    rw [sub_self, abs_zero]
    linarith only [hl]

theorem upper (ha₀ : a 0 = 0) (hA' : A.Nonempty) (hb : Blocked β n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n) (hb' : B ⊆ layer n)
    (haZ : Disjoint A Z) (hbZ : Disjoint B Z)
    (hA : Room n k l a (shell n A (16*l)))
    (hfar : ∀ y ∈ B, ∀ x ∈ A, 32*l ≤ |(y 0 : ℝ) - x 0| + |(y 1 : ℝ) - x 1|) :
    Equator.Prior.cmi (sample β n) (flat Z) (flat A ∪ flat B) (shell n A (16*l)) ≤
      (columns k).card * C := by
  have time {S : Finset UniqueCFT.Entropy.Sweep.Site} : Disjoint (shell n A (16*l)) (flat S) := by
    refine Finset.disjoint_left.mpr fun x hx hi => ?_
    obtain ⟨i, _, rfl⟩ := flat_mem.mp hi
    have h := (mem_shell.mp hx).2.1
    exact absurd h (show ¬(1 : ℤ) ≤ 0 by norm_num)
  rw [cmi_swap]
  refine grid hb hc hl (flat_box hz) (fun _ h => (mem_shell.mp h).1)
    (Finset.union_subset (flat_box ha) (flat_box hb'))
    (sheets (n := n) (X := A) (ρ := 16*l) ?_) time (Finset.disjoint_union_left.mpr ⟨flat_disjoint haZ, flat_disjoint hbZ⟩)
    ?_ (fun x h => (hA x h).1) (fun x h => (hA x h).2) ?_
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := flat_mem.mp hx
      exact Or.inl rfl
    exact Or.inr hx
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨i, hi, rfl⟩ := flat_mem.mp hy
      linarith only [Equator.Arm.Opening.Guard.shell_inner hx hi, hl]
    obtain ⟨i, hi, rfl⟩ := flat_mem.mp hy
    obtain ⟨j, hj, he⟩ := Equator.Arm.Opening.Guard.depth_attained (p := i 0) (q := i 1) hA'
    have hd := hfar i hi j hj
    rw [← he] at hd
    have h := Equator.Arm.Opening.Guard.shell_outer hx (i := i) (by linarith only [hd])
    linarith only [hl, h]
  · intro x hx
    rw [ha₀, Int.cast_zero, sub_zero]
    obtain ⟨_, h₀, h⟩ := mem_shell.mp hx
    have ht : (1:ℝ) ≤ x 0 := by exact_mod_cast h₀
    rw [abs_of_nonneg (zero_le_one.trans ht)]
    have h' := (abs_le.mp h).2
    unfold Equator.Arm.Opening.Guard.rise at h'
    linarith only [h', hl, Equator.Arm.Opening.Guard.depth_nonneg A (x 1) (x 2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate
end
