module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Block
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity

/-! Extend the nonconstant factors of a finite channel by zero
to a full grid. An active factor reads either a color or a single
letter. Only the smaller zone of the grid can contribute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Finset
open scoped Classical

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ} {Δ C r : ℝ}
    {K : Reference.Channel (width m) A} {mark : Fin 2 → A → ℝ}
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

abbrev Mode (A : Type) := Fin 2 ⊕ A

def read (mark : Fin 2 → A → ℝ) (a : A) (j : Mode A) : ℝ :=
  j.elim (fun i => mark i a) (fun b => if b = a then 1 else 0)

structure Fourier (m : ℕ) (A Θ : Type) [Fintype A] [Fintype Θ] (Δ C : ℝ) where
  base : Θ
  amp : A → Θ → ℂ
  z : Θ → Grid m → Mode A → ℂ
  total : ∀ c, ∑ θ, ‖amp c θ‖ ≤ C
  mass : ∀ θ, ∑ c, amp c θ = if θ = base then 1 else 0
  zero : ∀ i, z base i = 0
  slope : ∀ θ i j, ‖z θ i (.inl j)‖ ≤ C * (width m:ℝ)^(Δ-3)
  remainder : ∀ θ i a, ‖z θ i (.inr a)‖ ≤ C * ((width m:ℝ)^(Δ-3))^2

def Fourier.Realizes (P : Fourier m A Θ Δ C) (K : Reference.Channel (width m) A)
    (mark : Fin 2 → A → ℝ) (r : ℝ) : Prop :=
  ∀ (y : Site → A) c, Complex.ofReal ((K.rule (fun j => y j.val)).mass c) =
    ∑ θ, P.amp c θ * ∏ i ∈ zone m r,
      (1 + ∑ j, P.z θ i j * Complex.ofReal (read mark (y i.val) j))

private theorem grid_mem (hi : Meet.Mixing.Interior K) (i : ↥K.cell) : i.val ∈ box m := by
  rw [box_mem_iff]
  intro k
  have h := hi _ i.property k
  simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  exact abs_le.mp (show |i.val k| ≤ (m:ℤ) by omega)

private def localWeight (d : ℝ) (v : Fin 2 → ℂ) (w : A → ℂ) (j : Mode A) :=
  j.elim (fun k => d * v k) w

private theorem sum_weight (d : ℝ) (v : Fin 2 → ℂ) (w : A → ℂ)
    (mark : Fin 2 → A → ℝ) (a : A) :
    (1 + ∑ j, localWeight d v w j * Complex.ofReal (read mark a j)) =
    1 + d * (∑ j, v j * mark j a) + w a := by
  rw [Fintype.sum_sum_type,mul_sum]
  simp [localWeight,read,mul_assoc,add_assoc,apply_ite Complex.ofReal]

theorem fourier (hi : Meet.Mixing.Interior K) (hr : 0 ≤ r) (hC : 0 < C)
    (h : Expansion K mark Δ C r) :
    ∃ (Θ : Type) (_ : Fintype Θ) (P : Fourier m A Θ Δ C), P.Realizes K mark r := by
  obtain ⟨Θ,_,o,a,v,w,ha,hm,ho,hv,hw,hcut,he⟩ := h
  let d := (width m:ℝ)^(Δ-3)
  have hd : 0 < d := Real.rpow_pos_of_pos (mesh_pos _) _
  let f : ↥K.cell → Grid m := fun i => ⟨i.val,grid_mem hi i⟩
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun i : Grid m => i.val) e)
  let p := fun θ i => localWeight d (v θ i) (w θ i)
  let z := fun θ => Function.extend f (p θ) 0
  have hz (θ) (i : ↥K.cell) : z θ (f i) = p θ i := hf.extend_apply _ _ _
  have h₀ (θ) i (hn : ¬∃ j, f j = i) : z θ i = 0 := Function.extend_apply' _ _ _ hn
  have hn (θ) i (hg : i ∉ zone m r) : z θ i = 0 := by
    by_cases hl : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hl
      rw [zone_iff hr,not_forall] at hg
      obtain ⟨k,hk⟩ := hg
      obtain ⟨hv',hw'⟩ := hcut θ j ⟨k,lt_of_not_ge hk⟩
      rw [hz]
      funext l
      cases l <;> simp [p,localWeight,hv',hw']
    exact h₀ _ _ hl
  refine ⟨Θ,inferInstance,⟨o,a,z,ha,hm,?_,?_,?_⟩,?_⟩
  · intro i
    by_cases hl : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hl
      rw [hz]
      funext l
      cases l <;> simp [p,localWeight,(ho j).1,(ho j).2]
    exact h₀ _ _ hl
  · intro θ i k
    by_cases hl : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hl
      rw [hz]
      change ‖Complex.ofReal d * v θ j k‖ ≤ C * d
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le,mul_comm]
      exact mul_le_mul_of_nonneg_right (hv _ _ _) hd.le
    rw [h₀ _ _ hl,Pi.zero_apply,norm_zero]
    exact (mul_pos hC hd).le
  · intro θ i k
    by_cases hl : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hl
      rw [hz]
      exact hw _ _ _
    rw [h₀ _ _ hl,Pi.zero_apply,norm_zero]
    exact mul_nonneg hC.le (sq_nonneg _)
  intro y c
  rw [he]
  refine sum_congr rfl fun θ _ => congrArg (a c θ * ·) ?_
  let g := fun i : ↥K.cell => 1 + d * (∑ j, v θ i j * mark j (y i.val)) + w θ i (y i.val)
  rw [← prod_extend_one_of_injective g hf (fun _ => mem_univ _)]
  let b := fun i : Grid m => 1 + ∑ j, z θ i j * Complex.ofReal (read mark (y i.val) j)
  refine (show ∏ i, Function.extend f g 1 i = ∏ i, b i from ?_).trans
    (prod_subset (subset_univ _) fun i _ hg => by simp [b,hn θ i hg]).symm
  refine prod_congr rfl fun i _ => ?_
  by_cases hl : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := hl
    dsimp only [b]
    rw [hf.extend_apply,hz]
    exact (sum_weight d _ _ mark _).symm
  simp [b,h₀ θ i hl,Function.extend_apply' _ _ _ hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
