module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Move one far face of the eight boxes of a corner combination by one
layer of cells. The change is a sum of four mixed differences between
the nearest and the farthest layer. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- All cells between two corners, both included. -/
@[expose] def cells (a b : Site) : Finset Site := Fintype.piFinset fun j => Finset.Icc (a j) (b j)

/-- One layer of the box. -/
@[expose] def slab (a b : Site) (j : Fin 3) (t : ℤ) : Finset Site := (cells a b).filter fun u => u j = t

theorem mem_cells {a b u : Site} : u ∈ cells a b ↔ ∀ j, a j ≤ u j ∧ u j ≤ b j := by
  simp only [cells,Fintype.mem_piFinset,Finset.mem_Icc]

theorem cells_near (a b : Site) (j : Fin 3) :
    cells a b \ slab a b j (a j) = cells (update a j (a j + 1)) b := by
  ext u
  simp only [slab,mem_sdiff,mem_filter,mem_cells]
  constructor
  · rintro ⟨h,hn⟩ i
    by_cases hi : i = j
    · subst i
      rw [update_self]
      have := (h j).1
      have h₁ : u j ≠ a j := fun he => hn ⟨h,he⟩
      exact ⟨by omega,(h j).2⟩
    · rw [update_of_ne hi]
      exact h i
  · intro h
    have hj := h j
    rw [update_self] at hj
    refine ⟨fun i => ?_,fun hn => by omega⟩
    by_cases hi : i = j
    · subst i
      exact ⟨by omega,hj.2⟩
    · have := h i
      rwa [update_of_ne hi] at this

theorem cells_far (a b : Site) (j : Fin 3) :
    cells a b \ slab a b j (b j) = cells a (update b j (b j - 1)) := by
  ext u
  simp only [slab,mem_sdiff,mem_filter,mem_cells]
  constructor
  · rintro ⟨h,hn⟩ i
    by_cases hi : i = j
    · subst i
      rw [update_self]
      have := (h j).2
      have h₁ : u j ≠ b j := fun he => hn ⟨h,he⟩
      exact ⟨(h j).1,by omega⟩
    · rw [update_of_ne hi]
      exact h i
  · intro h
    have hj := h j
    rw [update_self] at hj
    refine ⟨fun i => ?_,fun hn => by omega⟩
    by_cases hi : i = j
    · subst i
      exact ⟨hj.1,by omega⟩
    · have := h i
      rwa [update_of_ne hi] at this

theorem cells_both (a b : Site) (j : Fin 3) :
    cells a b \ (slab a b j (a j) ∪ slab a b j (b j)) =
      cells (update a j (a j + 1)) (update b j (b j - 1)) := by
  rw [← cells_far]
  ext u
  simp only [mem_sdiff,mem_union,slab,mem_filter,← cells_near]
  tauto

variable {A : Type} [Fintype A] {c : Site} {L : ℕ}

/-- The corner combination of the cell v with the far corner b. -/
@[expose] def cut (P : Sensor A c L) (x : Site → A) (v b : Site) (σ : Ω) : ℝ :=
  corners (fun u => load P x (cells u b) σ) v

theorem cut_step (P : Sensor A c L) (x : Site → A) (v b : Site) (j : Fin 3) (σ : Ω) :
    cut P x v b σ - cut P x v (update b j (b j - 1)) σ =
      ∑ h with h j = false, sign h * mixedLoad P x (cells (v + step h) b)
        (slab (v + step h) b j (v j)) (slab (v + step h) b j (b j)) σ := by
  let f (h : Fin 3 → Bool) := sign h * (load P x (cells (v + step h) b) σ -
    load P x (cells (v + step h) (update b j (b j - 1))) σ)
  have h₁ : cut P x v b σ - cut P x v (update b j (b j - 1)) σ = ∑ h, f h := by
    unfold cut corners
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun h _ => (mul_sub ..).symm
  have h₂ : ∑ h, f h = ∑ h with h j = false, (f h + f (update h j true)) := by
    rw [← sum_filter_add_sum_filter_not univ (fun h : Fin 3 → Bool => h j = false),sum_add_distrib]
    refine congrArg (_ + ·) (sum_nbij' (fun h => update h j false) (fun h => update h j true)
      ?_ ?_ ?_ ?_ ?_)
    · exact fun h _ => mem_filter.mpr ⟨mem_univ _,update_self ..⟩
    · exact fun h _ => mem_filter.mpr ⟨mem_univ _,by simp⟩
    · intro h hh
      have : h j = true := by simpa using (mem_filter.mp hh).2
      rw [update_idem,← this,update_eq_self]
    · intro h hh
      rw [update_idem,← (mem_filter.mp hh).2,update_eq_self]
    · intro h hh
      have : h j = true := by simpa using (mem_filter.mp hh).2
      rw [update_idem,← this,update_eq_self]
  rw [h₁,h₂]
  refine sum_congr rfl fun h hh => ?_
  have hj := (mem_filter.mp hh).2
  have hs : sign (update h j true) = -sign h := by
    unfold sign
    rw [← mul_prod_erase univ _ (mem_univ j),← mul_prod_erase univ (fun i => if h i then (-1:ℝ) else 1)
      (mem_univ j),update_self,hj]
    have he : ∏ i ∈ univ.erase j, (if update h j true i then (-1:ℝ) else 1) =
        ∏ i ∈ univ.erase j, if h i then (-1:ℝ) else 1 :=
      prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
    rw [he]
    simp
  have hv : v + step (update h j true) = update (v + step h) j ((v + step h) j + 1) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [step,hj]
    · simp [step,update_of_ne hi]
  have hv' : (v + step h) j = v j := by simp [step,hj]
  unfold f mixedLoad
  rw [hs,hv,← hv',cells_near,cells_far,cells_both]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
