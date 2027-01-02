module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Potential
import Mathlib.Tactic.Ring

/-! Differentiate each coefficient at the real parameter zero, without any convergence assumption on the resulting formal series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset PowerSeries WordJet
open scoped Classical

variable {ι : Type} {f g : ℝ → Direction} {u v : Direction}

def Rate (f : ℝ → Direction) (u : Direction) : Prop :=
  ∀ n, HasDerivAt (fun t => coeff n (f t)) (coeff n u) 0

namespace Rate

theorem const (a : Direction) : Rate (fun _ => a) 0 := by
  intro n
  rw [map_zero]
  exact hasDerivAt_const (0:ℝ) (coeff n a)

theorem mul (hf : Rate f u) (hg : Rate g v) :
    Rate (fun t => f t * g t) (u * g 0 + f 0 * v) := by
  intro n
  simp only [map_add,coeff_mul,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hf i.1).mul (hg i.2)

theorem right (hf : Rate f u) (a : Direction) :
    Rate (fun t => f t * a) (u * a) := by
  simpa only [mul_zero,add_zero] using hf.mul (const a)

theorem left (hg : Rate g v) (a : Direction) :
    Rate (fun t => a * g t) (a * v) := by
  simpa only [zero_mul,zero_add] using (const a).mul hg

theorem sum {s : Finset ι} {F : ι → ℝ → Direction} {U : ι → Direction}
    (h : ∀ i ∈ s, Rate (F i) (U i)) : Rate (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, U i) := by
  intro n
  simp only [map_sum]
  exact HasDerivAt.fun_sum fun i hi => h i hi n

theorem solve {a : ℝ → Direction} {b : Direction} (hf : Rate f u) (hg : Rate g v)
    (h₀ : ∀ t, constantCoeff (f t) = 1) (he : ∀ t, f t * a t = g t)
    (hd : u * a 0 + f 0 * b = v) : Rate a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he' (t : ℝ) : coeff n (a t) = coeff n (g t) -
        ∑ i ∈ range n, coeff (i+1) (f t) * coeff (n-(i+1)) (a t) := by
      rw [← he t,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ',coeff_zero_eq_constantCoeff_apply,h₀,Nat.sub_zero,one_mul,
        add_sub_cancel_left]
    have hu : coeff 0 u = 0 := by
      have h := hf 0
      simp only [coeff_zero_eq_constantCoeff_apply,h₀] at h
      rw [coeff_zero_eq_constantCoeff_apply]
      exact h.unique (hasDerivAt_const _ _)
    have hd' : coeff n b = coeff n v - ∑ i ∈ range n,
        (coeff (i+1) u * coeff (n-(i+1)) (a 0) +
          coeff (i+1) (f 0) * coeff (n-(i+1)) b) := by
      rw [← hd,map_add,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',sum_range_succ'
          (fun i => coeff i (f 0) * coeff (n-i) b),hu,zero_mul,
        coeff_zero_eq_constantCoeff_apply,h₀,Nat.sub_zero,one_mul,sum_add_distrib]
      ring
    simp_rw [he',hd']
    exact (hg n).sub (HasDerivAt.fun_sum fun i hi => (hf (i+1)).mul
      (ih (n-(i+1)) (by have := mem_range.mp hi; omega)))

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
