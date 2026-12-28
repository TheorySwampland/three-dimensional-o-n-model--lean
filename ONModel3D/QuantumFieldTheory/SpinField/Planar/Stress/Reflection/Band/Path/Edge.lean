module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Count
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

/-! Differentiating one bond transfers a selected endpoint with all remaining paths unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

def edge (r : ℝ) (b : Bool) : ℝ :=
  if b then Real.exp r - Real.exp (-r) else Real.exp (-r)

def slope (r : ℝ) (b : Bool) : ℝ :=
  if b then Real.exp r + Real.exp (-r) else -Real.exp (-r)

theorem edge_nonneg {r : ℝ} (hr : 0 ≤ r) (b : Bool) : 0 ≤ edge r b := by
  cases b
  · exact (Real.exp_pos _).le
  · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self hr))

theorem continuous_edge (b : Bool) : Continuous (fun r => edge r b) := by
  cases b <;> simp [edge] <;> fun_prop

theorem derivative_edge (r : ℝ) (b : Bool) :
    HasDerivAt (fun t => edge t b) (slope r b) r := by
  have hd : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-r)) r := by
    simpa using (hasDerivAt_id' r).neg.exp
  cases b
  · exact hd
  · simpa only [edge, slope, ↓reduceIte, sub_neg_eq_add] using! (Real.hasDerivAt_exp r).sub hd

variable {E V : Type} [DecidableEq E]

private def toggle (e : E) (w : E → Bool) : E → Bool :=
  Function.update w e (!w e)

private theorem toggle_twice (e : E) : Function.Involutive (toggle e) := by
  intro w
  simp [toggle]

theorem sum_edge [Fintype E] (e : E) (f : (E → Bool) → ℝ) :
    (∑ w, (f (Function.update w e false) + f (Function.update w e true))) = 2 * ∑ w, f w := by
  have he (w : E → Bool) :
      f (Function.update w e false) + f (Function.update w e true) = f w + f (toggle e w) := by
    cases h : w e
    · have h₀ : Function.update w e false = w := by rw [← h]; simp
      simp only [toggle, h, h₀, Bool.not_false]
    · have h₁ : Function.update w e true = w := by rw [← h]; simp
      simp only [toggle, h, h₁, Bool.not_true, add_comm]
  simp_rw [he]
  rw [Finset.sum_add_distrib, two_mul]
  exact congrArg ((∑ w, f w) + ·) (Equiv.sum_comp (toggle_twice e).toPerm f)

namespace Network

variable [Fintype V] {g : Network V E} {x y z : V} {e : E}

theorem Ends.transfer (he : g.Ends e x y) (w : E → Bool) (z : V)
    (p : List (V × V)) (r : ℝ) :
    let a := Function.update w e false
    let b := Function.update w e true
    slope r false * g.number a ((x, z) :: p) + slope r true * g.number b ((x, z) :: p) ≤
      edge r false * g.number a ((y, z) :: p) + edge r true * g.number b ((y, z) :: p) := by
  have h := he.merge_le (Function.update w e false) z p
  rw [Function.update_idem] at h
  have hh := (he.inserted w).number_eq z p
  simp only [slope, edge, ↓reduceIte, Bool.false_eq_true, ← hh]
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-r)).le]

theorem Ends.single_transfer (he : g.Ends e x y) (w : E → Bool) (z : V) (r : ℝ) :
    let a := Function.update w e false
    let b := Function.update w e true
    slope r false * g.number a [(x, z)] + slope r true * g.number b [(x, z)] =
      edge r false * g.number a [(y, z)] + edge r true * g.number b [(y, z)] := by
  have h := he.merge_eq (Function.update w e false) z
  rw [Function.update_idem] at h
  have hh := (he.inserted w).number_eq z []
  simp only [slope, edge, ↓reduceIte, Bool.false_eq_true, ← hh]
  linarith [congrArg (Real.exp (-r) * ·) h]

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
