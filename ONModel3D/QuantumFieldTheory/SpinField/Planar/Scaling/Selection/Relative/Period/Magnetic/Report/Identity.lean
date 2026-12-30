module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Fourier
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Expand in active sites and assign a single mode to each.
Taking real parts gives a real coefficient for every product,
with zero total mass for every nonempty set of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Finset
open scoped Classical

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ} {Δ C r : ℝ}
    {K : Reference.Channel (width m) A} {mark : Fin 2 → A → ℝ}

abbrev Active (m : ℕ) (r : ℝ) := ↥(zone m r).powerset

def observable (mark : Fin 2 → A → ℝ) (y : Site → A) (s : Finset (Grid m))
    (j : Fin s.card → Mode A) :=
  ∏ i, read mark (y (site s i).val) (j i)

namespace Fourier

variable (P : Fourier m A Θ Δ C)

def coefficient (c : A) (θ : Θ) (s : Finset (Grid m)) (j : Fin s.card → Mode A) : ℝ :=
  (P.amp c θ * ∏ i, P.z θ (site s i) (j i)).re

theorem coefficient_total (θ : Θ) (s : Finset (Grid m)) (j : Fin s.card → Mode A) :
    ∑ c, P.coefficient c θ s j = if s = ∅ then (if θ = P.base then 1 else 0) else 0 := by
  simp only [coefficient,← Complex.re_sum,← sum_mul,P.mass]
  by_cases h : θ = P.base
  · subst θ
    by_cases hs : s = ∅
    · subst s
      have : IsEmpty (Fin (∅ : Finset (Grid m)).card) := inferInstanceAs (IsEmpty (Fin 0))
      rw [prod_of_isEmpty]
      simp
    have hp := card_pos.mpr (ne_empty_iff_nonempty.mp hs)
    have hz : (∏ i, P.z P.base (site s i) (j i)) = 0 :=
      prod_eq_zero (mem_univ ⟨0,hp⟩) (by rw [P.zero,Pi.zero_apply])
    simp [hs,hz]
  simp [h]

private theorem single (mark : Fin 2 → A → ℝ) (y : Site → A) (c : A) (θ : Θ)
    (s : Finset (Grid m)) :
    (P.amp c θ * ∏ i ∈ s, ∑ j, P.z θ i j * Complex.ofReal (read mark (y i.val) j)).re =
      ∑ j, P.coefficient c θ s j * observable mark y s j := by
  rw [← prod_site s (fun i => ∑ j, P.z θ i j * Complex.ofReal (read mark (y i.val) j)),
    Fintype.prod_sum,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [prod_mul_distrib,← Complex.ofReal_prod,← mul_assoc,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

variable {P}

theorem Realizes.identity (h : P.Realizes K mark r) (y : Site → A) (c : A) :
    (K.rule (fun j => y j.val)).mass c =
      ∑ θ, ∑ s : Active m r, ∑ j, P.coefficient c θ s.val j * observable mark y s.val j := by
  have he := congrArg Complex.re (h y c)
  rw [Complex.ofReal_re,Complex.re_sum] at he
  refine he.trans (sum_congr rfl fun θ _ => ?_)
  rw [prod_one_add,mul_sum,Complex.re_sum,← sum_coe_sort]
  exact sum_congr rfl fun s _ => P.single mark y c θ s.val

end Fourier
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
