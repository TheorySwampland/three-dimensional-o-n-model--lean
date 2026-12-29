module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Surface

/-! The six faces are cut at two positive distances from their
edges. A finite list of endpoint cubes contains all crossings and
all missing ends of the shortened strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

open Stiffness.Geometry (mem_move_box)
open PhaseDiagram.Pressure (box_mem_iff)

abbrev Line := {p : Fin 3 × Fin 3 // p.1 ≠ p.2} × Bool × Bool
abbrev Tip := Fin 3 → Bool × Bool

def signed (b : Bool) (t : ℤ) := if b then t else -t

theorem signed_abs (b : Bool) {t : ℤ} (ht : 0 ≤ t) : |signed b t| = t := by
  cases b <;> simp [signed,abs_of_nonneg ht]

theorem choose_sign (x t : ℤ) : ∃ b, |x - signed b t| = abs (|x| - t) := by
  by_cases h : 0 ≤ x
  · exact ⟨true,by simp [signed,abs_of_nonneg h]⟩
  refine ⟨false,?_⟩
  rw [abs_of_neg (lt_of_not_ge h)]
  simp only [signed,Bool.false_eq_true,↓reduceIte]
  rw [show x - -t = -(-x - t) by omega,abs_neg]

def center (n : ℕ) (c : Tip) : Site := fun j =>
  signed (c j).1 (if (c j).2 then 4*(n:ℤ) else 3*(n:ℤ))

theorem center_far (n : ℕ) (c : Tip) (j : Fin 3) : 3*(n:ℤ) ≤ |center n c j| := by
  unfold center
  split <;> rw [signed_abs _ (by omega)]
  omega

def End (n v : ℕ) (c : Tip) (x : Site) := x ∈ move (center n c) (box (2*v))

def Clear (n w : ℕ) (x : Site) := ∀ j, 4*(w:ℤ) < abs (|x j| - 3*(n:ℤ))

def Middle (n v : ℕ) (x : Site) (j : Fin 3) :=
  |x j| + 2*(v:ℤ) < 4*(n:ℤ) ∧ 2*(v:ℤ) < abs (|x j| - 3*(n:ℤ))

def Strip (n w v : ℕ) (p : Line) (x : Site) : Prop :=
  x p.1.val.1 = signed p.2.1 (4*(n:ℤ)) ∧
    |x p.1.val.2 - signed p.2.2 (3*(n:ℤ))| ≤ 4*(w:ℤ) ∧
    ∀ j, j ≠ p.1.val.1 → j ≠ p.1.val.2 → Middle n v x j

variable {x : Site} {p : Line}

theorem Strip.occupied (h : Strip n w v p x) : ¬Clear n w x := by
  intro hx
  have hu := abs_abs_sub_abs_le_abs_sub (x p.1.val.2) (signed p.2.2 (3*(n:ℤ)))
  rw [signed_abs _ (by omega)] at hu
  exact (hx p.1.val.2).not_ge (hu.trans h.2.1)

theorem tip_exists (h : ∀ j, abs (|x j| - 3*(n:ℤ)) ≤ 2*(v:ℤ) ∨
    abs (|x j| - 4*(n:ℤ)) ≤ 2*(v:ℤ)) : ∃ c, End n v c x := by
  have hu (j) : ∃ a : Bool × Bool,
      |x j - signed a.1 (if a.2 then 4*(n:ℤ) else 3*(n:ℤ))| ≤ 2*(v:ℤ) := by
    rcases h j with h₁|h₁
    · obtain ⟨b,hb⟩ := choose_sign (x j) (3*(n:ℤ))
      exact ⟨(b,false),hb.trans_le h₁⟩
    obtain ⟨b,hb⟩ := choose_sign (x j) (4*(n:ℤ))
    exact ⟨(b,true),hb.trans_le h₁⟩
  choose c hc using hu
  exact ⟨c,mem_move_box.mpr fun j => by simpa only [center,Nat.cast_mul,Nat.cast_ofNat] using hc j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
