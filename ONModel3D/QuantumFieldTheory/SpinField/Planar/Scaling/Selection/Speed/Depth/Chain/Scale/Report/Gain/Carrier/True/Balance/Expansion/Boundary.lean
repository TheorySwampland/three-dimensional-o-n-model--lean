module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Exterior
import Mathlib.Tactic.Ring

/-! The exterior term may contain very large constants and primitive
values. Clip their sum only after subtracting the bounded central energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}

def energyBlock {m N : ℕ} (P : Precision) (s : ℕ) (H : ∀ r, Word A r → ℝ)
    (x : Word (Word A m) N) := energy (stub P H s) (combine N m) ((group A N m).symm x)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Room.energy_gap (hr : Room m s a n N) (P : Precision) (H : ∀ r, Word A r → ℝ) :
    Outside n (fun x : Word (Word A m) N =>
      energyBlock P s H x - bulk a (localBlock P m s H) x) := by
  intro x y he
  have ha : box (combine a m) ⊆ box (3*combine N m/4) :=
    box_subset (by have := hr.inner; omega)
  have hj : combine n m + s ≤ combine a m := by
    have h₁ := Nat.mul_le_mul_right (Stress.Fixed.Construction.Mesh.Root.Block.width m) hr.separation
    rw [add_mul] at h₁
    have h₂ := child_room m s
    unfold combine at h₂ ⊢
    omega
  have hb := ungroup_agrees he
  simp only [energyBlock,bulk,localBlock,chunk_sum P H hr.cover,energy_cells P H hr.cutoff,
    ← sum_sdiff_eq_sub ha]
  exact sum_congr rfl fun j hu => cell_agrees P H hj (mem_sdiff.mp hu).2 hb

def Boundary {X : Type} [Fintype X] (P : Precision) (p : Law (Word X N)) (k n : ℕ)
    (D E : Word X N → ℝ) : Prop :=
  ∃ B : Word X N → ℝ, Outside n B ∧ (∀ x, |B x| ≤ P.H^5) ∧
    Moment p k (P.err 26) (fun x => D x - (E x+B x))

theorem Gauge.energy (h : Gauge P hh k 24 (trimmed P f s - trimmed P g s - trimmed P H s))
    (hq : ∀ S x, 0 < entries q S x) (hk : 1 ≤ k) (hw : Within P (combine N m))
    (hr : Room m s a n N) (ha : n+s+1 ≤ a) (hN : a+s+1 ≤ N)
    {L : Word (Word A m) N → ℝ} (hL : ∀ x, |L x| ≤ P.H)
    (hB : Bulk P (blockTable q hq m N) k a n 8 12 L
      (fun y => localBlock P m s f y - localBlock P m s g y)) :
    Boundary P (blockTable q hq m N) k n L (energyBlock P s H) := by
  obtain ⟨J,hJ,hE⟩ := h.grouped hq hk (hw.lower hr.interior) ha hN
  obtain ⟨Y,hY,_,hD⟩ := hB.split
  let B := fun x : Word (Word A m) N => Y x + J x -
    (energyBlock P s H x - bulk a (localBlock P m s H) x)
  have h₀ : Outside n B := fun x y e => congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (hY x y e) (hJ x y e)) (hr.energy_gap P H x y e)
  have h₁ (x : Word (Word A m) N) : |L x - energyBlock P s H x| ≤ P.H^5 :=
    P.abs_sub (i := 1) (by rw [pow_one]; exact hL x) (energy_bound hw H s _)
  have h₂ : Moment (blockTable q hq m N) k (P.err 26)
      (fun x => L x - energyBlock P s H x - B x) := by
    refine (hD.join hE hk).dom fun x => le_of_eq (congrArg abs ?_)
    unfold B
    ring
  refine ⟨fun x => Spin.cut (P.H^5) (B x),fun x y e => congrArg _ (h₀ x y e),
    fun _ => Spin.cut_bound (P.pow_pos _).le _,?_⟩
  simp only [← sub_sub]
  exact h₂.cap h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
