module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Construct the signed observation of one marked marginal. Forget
the rest of the history, then use only the original law to distribute
the result back over terminal atoms in that fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Meet.Sparse
open Finset PowerSeries
open scoped Classical

variable {H : History} {z : Path H} {t : Change} {Y : Type}

/-- The raw mark can be signed. There is no division by a zero
conditional probability in the identities that define this test. -/
structure Test (z : Path H) (t : Change) (Y : Type) (p : t.Ω → Direction)
    (q : t.Ω → Shift) (B : ℝ) where
  report : H.law.Ω → Y
  key : t.Ω → Y
  mark : H.law.Ω → ℝ
  bounded : ∀ x ∈ H.law.atoms, |mark x| ≤ B
  left : ∀ y ∈ t.atoms, 0 < t.q y →
    (∑ x ∈ H.law.atoms with report x = key y,
      C (mark x) * (C (H.law.p x) * z.second x H.length)) = C (fiber t.origin key (key y)) * p y
  right : ∀ y ∈ t.atoms, 0 < t.q y →
    (∑ x ∈ H.law.atoms with report x = key y,
      C (C (mark x)) * (C (C (H.law.q x)) * z.first x H.length)) =
        C (C (fiber t.origin key (key y))) * q y

namespace Test

variable {p : t.Ω → Direction} {q : t.Ω → Shift} {B : ℝ} (T : Test z t Y p q B)

def kernel (x : H.law.Ω) (y : t.Ω) : ℝ :=
  if T.report x = T.key y then
    (t.q y / fiber t.origin T.key (T.report x)) * T.mark x else 0

theorem kernel_bound (x : H.law.Ω) (hx : x ∈ H.law.atoms) :
    ∑ y ∈ t.atoms, |T.kernel x y| ≤ B := by
  let m := fiber t.origin T.key (T.report x)
  have hn : 0 ≤ m := fiber_nonneg _ _ _
  calc
    _ = ∑ y ∈ t.atoms with T.key y = T.report x, (t.q y / m) * |T.mark x| := by
      rw [sum_filter]
      refine sum_congr rfl fun y hy => ?_
      by_cases h : T.report x = T.key y
      · rw [kernel, ite_eq_left h, ite_eq_left h.symm, abs_mul, abs_of_nonneg (div_nonneg (t.hq _ hy) hn)]
      · rw [kernel, ite_eq_right h, ite_eq_right (Ne.symm h), abs_zero]
    _ = (m / m) * |T.mark x| := by
      simp only [div_eq_mul_inv, ← sum_mul]
      rfl
    _ ≤ _ := (mul_le_of_le_one_left (abs_nonneg _) (div_self_le_one m)).trans (T.bounded _ hx)

private theorem reexpand {R : Type*} [CommRing R] (c : ℝ →+* R)
    (f : H.law.Ω → R) (g : t.Ω → R) (y : t.Ω) (hy : y ∈ t.atoms)
    (h : 0 < t.q y → (∑ x ∈ H.law.atoms with T.report x = T.key y, c (T.mark x) * f x) =
      c (fiber t.origin T.key (T.key y)) * g y) :
    c (t.q y) * g y = ∑ x ∈ H.law.atoms, c (T.kernel x y) * f x := by
  let m := fiber t.origin T.key (T.key y)
  have hm : t.q y ≤ m := single_le_sum (f := t.q)
    (fun _ hx => t.hq _ (mem_filter.mp hx).1) (mem_filter.mpr ⟨hy, rfl⟩)
  calc
    _ = c (t.q y / m) *
        ∑ x ∈ H.law.atoms with T.report x = T.key y, c (T.mark x) * f x := by
      rcases (t.hq y hy).eq_or_lt with hz | hpos
      · rw [← hz, zero_div, map_zero, zero_mul, zero_mul]
      rw [h hpos, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hpos.trans_le hm).ne']
    _ = _ := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases he : T.report x = T.key y
      · rw [ite_eq_left he, kernel, ite_eq_left he, he, map_mul, mul_assoc]
      · rw [ite_eq_right he, mul_zero, kernel, ite_eq_right he, map_zero, zero_mul]

include T in
theorem projection : Projection z t.atoms (fun y => C (t.q y) * p y)
    (fun y => C (C (t.q y)) * q y) B := by
  refine ⟨T.kernel, T.kernel_bound, fun y hy => ?_⟩
  exact ⟨T.reexpand C (fun x => C (H.law.p x) * z.second x H.length) p y hy (T.left y hy),
    T.reexpand (C.comp C) (fun x => C (C (H.law.q x)) * z.first x H.length) q y hy (T.right y hy)⟩

end Test
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
