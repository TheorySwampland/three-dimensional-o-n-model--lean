module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation.Form
import Mathlib.Tactic.Ring

/-! Separate the top input degree from all nonlinear lower-degree
terms of the stationary formal output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation

open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open Reference.Substitution (mon)
open Axis (pull line line_zero terms mem_terms term_pull monomial_line)
open scoped Classical Topology

variable {n m k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]


open Update.Power (extract)

variable (Z : Series (Fin (n+1)) E)

theorem component (hk : k ∈ range n) :
    extract ((n+1)^2) (n+1)
      (fun t => term (Finsupp.single () (k+2)) (pull (line (lower n t)) Z)) =
    ∑ d ∈ terms (Fin (n+1)) (n+1), if d.degree = k+2 ∧ mass d = n+1 then term d Z else 0 := by
  have hl := mem_range.mp hk
  simp_rw [straight Z _ (by omega : k+2 ≤ n+1)]
  unfold extract
  simp only [smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  by_cases he : d.degree = k+2
  · simp only [ite_true,he,true_and]
    change extract ((n+1)^2) (n+1) (fun t => mon d (lower n t) • term d Z) = _
    rw [extract_component Z hd]
    by_cases hm : mass d = n+1
    · simp [hm,mass_low hm (by omega)]
    simp [hm]
  simp [he]

theorem breakdown :
    term (Finsupp.single () (n+1)) (pull (path n) Z) =
      term (Finsupp.single () 1) (pull (line (top n)) Z) +
      ∑ k ∈ range n, extract ((n+1)^2) (n+1)
        (fun t => term (Finsupp.single () (k+2)) (pull (line (lower n t)) Z)) := by
  rw [weighted,first,sum_congr rfl (fun k hk => component Z hk),sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hl := mem_terms.mp hd
  by_cases hm : mass d = n+1
  · have hp : 0 < d.degree := by
      by_contra! hh
      have hz := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero hh)
      simp [hz,mass] at hm
    by_cases hi : d.degree = 1
    · simp [hm,hi]
    rw [sum_eq_single_of_mem (d.degree-2) (mem_range.mpr (by omega))]
    · rw [ite_eq_left hm,ite_eq_right (fun h => hi h.1),ite_eq_left ⟨by omega,hm⟩,zero_add]
    intro i _ h
    exact ite_eq_right (fun h' => h (by omega))
  simp [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation
end
