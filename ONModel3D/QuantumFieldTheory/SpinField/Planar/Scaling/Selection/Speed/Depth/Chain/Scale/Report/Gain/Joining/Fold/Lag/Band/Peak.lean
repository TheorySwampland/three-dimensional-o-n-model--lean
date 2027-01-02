module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Label
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At each physical time take a finite maximum over the active radii and every coefficient through the requested order. The maximum concerns the same original observable even when different radii use different relay systems. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}

abbrev Field (κ : Type) := ℕ → ℕ → κ → ℕ → ℝ

variable (Y : Field κ)

def Live (F : Flow.Frame κ) (K j i : ℕ) : Prop :=
  i ≤ j ∧ (j:ℝ)^K ≤ (Axis.scale F i j).val

def table (F : Flow.Frame κ) (K k : ℕ) (a : ℝ) (j : ℕ)
    (z : Fin (j+1) × κ × Fin (k+1)) : ℝ :=
  if Live F K j z.1 then Y j z.1 z.2.1 z.2.2 / level a j z.2.2 else 0

def peak (F : Flow.Frame κ) (K k : ℕ) (a : ℝ) (j : ℕ) :=
  ‖table Y F K k a j‖

theorem peak_nonneg (F : Flow.Frame κ) (K k : ℕ) (a : ℝ) (j : ℕ) :
    0 ≤ peak Y F K k a j := norm_nonneg _

theorem peak_le (hP : 0 ≤ P)
    (h : ∀ i, Live F K j i → ∀ c h, h ≤ k → |Y j i c h| ≤ P * level a j h) :
    peak Y F K k a j ≤ P := by
  refine (pi_norm_le_iff_of_nonneg hP).mpr fun z => ?_
  rw [table]
  split
  · rename_i hi
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (level_pos ..),div_le_iff₀ (level_pos ..)]
    exact h _ hi _ _ (Nat.le_of_lt_succ z.2.2.isLt)
  rwa [norm_zero]

theorem peak_bound (hi : Live F K j i) (c : κ) (hh : h ≤ k) (a : ℝ) :
    |Y j i c h| ≤ peak Y F K k a j * level a j h := by
  let z : Fin (j+1) × κ × Fin (k+1) :=
    (⟨i,Nat.lt_succ_of_le hi.1⟩,c,⟨h,Nat.lt_succ_of_le hh⟩)
  have he := norm_le_pi_norm (table Y F K k a j) z
  rw [table,ite_eq_left hi,Real.norm_eq_abs,abs_div,abs_of_pos (level_pos ..)] at he
  exact (div_le_iff₀ (level_pos ..)).mp he

def Step (F : Flow.Frame κ) (K k : ℕ) (a : ℝ) (j : ℕ) : Prop :=
  ∀ i, Live F K j i → ∀ c h, h ≤ k →
    |Y j i c h| ≤ (exp (-a)*peak Y F K k a (j-1) +
      10*slack a + 8*slack a*peak Y F K k a j) * level a j h

theorem propagate (ha : 0 < a) (hC : 1 ≤ C)
    (hp : peak Y F K k a (j-1) ≤ C) (h : Step Y F K k a j) :
    peak Y F K k a j ≤ C := by
  have h₀ := peak_nonneg Y F K k a (j-1)
  have h₁ := peak_nonneg Y F K k a j
  have h₂ := slack_pos ha
  apply absorb ha hC
  refine (peak_le Y (by positivity) h).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le) le_rfl) le_rfl

theorem iterate {m : ℕ} (ha : 0 < a) (hC : 1 ≤ C)
    (hm : peak Y F K k a m ≤ C)
    (hs : ∀ j ∈ Ioc m n, Step Y F K k a j) (h : m ≤ n) :
    peak Y F K k a n ≤ C := by
  induction n, h using Nat.le_induction with
  | base => exact hm
  | succ n hn ih =>
    apply propagate Y ha hC _ (hs _ (mem_Ioc.mpr ⟨by omega,le_rfl⟩))
    exact ih fun j hj => hs _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2.trans (Nat.le_succ _)⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
