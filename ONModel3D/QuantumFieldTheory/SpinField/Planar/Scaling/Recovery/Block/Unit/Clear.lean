module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A fixed physical gap leaves twelve separation units between
the observed rectangle and the distant record. The argument also
applies when the observation is the full exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical StatisticalMechanics.PhaseDiagram.Pressure
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {e : Site × Site} {n M k : ℕ} {a : Spacing} {δ : ℝ} {B : Set Site} {x y : Site}

theorem subset_box (hl : e.1 ∈ box k) (hu : e.2 ∈ box k) :
    (rect e : Set Site) ⊆ (box k : Set Site) := by
  intro z hz
  exact (box_mem_iff _ _).mpr fun i =>
    ⟨((box_mem_iff _ _).mp hl i).1.trans (mem_rect.mp hz i).1,
      (mem_rect.mp hz i).2.trans ((box_mem_iff _ _).mp hu i).2⟩

theorem near (h : Size e n M) (hn : 1 ≤ n) (hy : y ∈ rect (inflate e k)) :
    ∃ x ∈ rect e, x-y ∈ box k := by
  let x : Site := fun i => max (e.1 i) (min (e.2 i) (y i))
  refine ⟨x,mem_rect.mpr (fun i => ?_),(box_mem_iff _ _).mpr (fun i => ?_)⟩
  · have := (h i).1
    unfold x
    omega
  · have := mem_rect.mp hy i
    simp only [inflate,Pi.sub_apply,x] at this ⊢
    omega

theorem far (hn : 1 ≤ n) (hδ : 16*a.val*n ≤ δ) (hg : δ ≤ a.val * ‖x-y‖) :
    12 * (n:ℝ) < ‖x-y‖ := by
  have he : a.val * (16*n) ≤ a.val * ‖x-y‖ :=
    (show a.val * (16*n) = 16*a.val*n by ring).trans_le (hδ.trans hg)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact lt_of_lt_of_le (by linarith only [hp]) (le_of_mul_le_mul_left he a.property)


theorem inner (h : Size e n M) (hn : 1 ≤ n) (hδ : 16*a.val*n ≤ δ)
    (hg : ∀ x ∈ (rect e : Set Site), ∀ y ∈ B, δ ≤ a.val * ‖x-y‖) :
    B ⊆ (rect (inflate e (12*n)) : Set Site)ᶜ := by
  intro y hy h'
  obtain ⟨x,hx,ht⟩ := near h hn h'
  have he := mem_box_norm.mp ht
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  exact (far hn hδ (hg x hx y hy)).not_ge he

theorem erosion (h : ∀ x : Site, x-y ∈ box k → x ∈ rect e) :
    y ∈ rect (erode e k) := by
  have lo := h (fun i => y i - k) ((box_mem_iff _ _).mpr (fun i => by
    simp only [Pi.sub_apply]; omega))
  have hi := h (fun i => y i + k) ((box_mem_iff _ _).mpr (fun i => by
    simp only [Pi.sub_apply]; omega))
  refine mem_rect.mpr fun i => ?_
  have hl := (mem_rect.mp lo i).1
  have hu := (mem_rect.mp hi i).2
  simp only [erode]
  omega

theorem outer (_h : Size e n M) (hn : 1 ≤ n) (hδ : 16*a.val*n ≤ δ)
    (hg : ∀ x ∈ (rect e : Set Site)ᶜ, ∀ y ∈ B, δ ≤ a.val * ‖x-y‖) :
    B ⊆ (rect (erode e (12*n)) : Set Site) := by
  intro y hy
  refine erosion (fun x hx => ?_)
  by_contra h
  have he := mem_box_norm.mp hx
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  exact (far hn hδ (hg x h y hy)).not_ge he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
