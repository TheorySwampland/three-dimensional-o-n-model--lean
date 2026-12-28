module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Moving
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common linear readings of a sparse path. A signed kernel allows one
bounded raw mark before conditioning. The estimates use the sum of its
absolute values in a row, with no dependence on the output alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries
open Meet.Sparse

namespace Thread

variable {H : History} {z : Path H} {Y : Type*} {T : Finset Y}
    {p : Y → Direction} {q : Y → Shift} {B : ℝ}

/-- The same bounded linear reading of the two unconditioned tables. -/
def Projection (z : Path H) (T : Finset Y) (p : Y → Direction) (q : Y → Shift) (B : ℝ) : Prop :=
  ∃ K : H.law.Ω → Y → ℝ, (∀ x ∈ H.law.atoms, ∑ y ∈ T, |K x y| ≤ B) ∧
    ∀ y ∈ T,
      p y = ∑ x ∈ H.law.atoms, C (K x y) * (C (H.law.p x) * z.second x H.length) ∧
      q y = ∑ x ∈ H.law.atoms, C (C (K x y)) * (C (C (H.law.q x)) * z.first x H.length)

theorem read_mul_left (m : ℕ) (v : Direction) (f : Shift) :
    read m (C v * f) = v * read m f := by simp [read, coeff_C_mul, mul_sum]

theorem read_finite {X : Type*} (s : Finset X) (f : X → Shift) (m : ℕ) :
    read m (∑ x ∈ s, f x) = ∑ x ∈ s, read m (f x) := by
  simp only [read, map_sum]
  exact sum_comm

theorem Projection.bound (h : Projection z T p q B) (k m : ℕ) (a : ℝ) :
    ∑ y ∈ T, testNorm k a (p y - read m (q y)) ≤ B * z.terminal k m a := by
  obtain ⟨K, hk, he⟩ := h
  let R x := C (H.law.p x) * z.second x H.length -
    C (H.law.q x) * read m (z.first x H.length)
  calc
    _ ≤ ∑ y ∈ T, ∑ x ∈ H.law.atoms, |K x y| * testNorm k a (R x) := by
      refine sum_le_sum fun y hy => ?_
      rw [(he y hy).1, (he y hy).2, read_finite, ← sum_sub_distrib]
      refine (map_sum_le_sum _ _ _).trans (sum_le_sum fun x _ => ?_)
      rw [read_mul_left, read_mul_left, ← mul_sub, test_scale]
    _ ≤ _ := by
      rw [sum_comm, Path.terminal, mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hk x hx) (apply_nonneg _ _)

theorem Projection.weighted {w : Y → ℝ} (hw : ∀ y ∈ T, 0 ≤ w y)
    (h : Projection z T (fun y => C (w y) * p y) (fun y => C (C (w y)) * q y) B)
    (k m : ℕ) (a : ℝ) :
    ∑ y ∈ T, w y * testNorm k a (p y - read m (q y)) ≤ B * z.terminal k m a := by
  refine le_trans (sum_le_sum fun y hy => ?_) (h.bound k m a)
  rw [read_mul_left, ← mul_sub, test_scale, abs_of_nonneg (hw y hy)]

end Thread

namespace Change

open Thread

variable {H : History} {z : Thread.Path H} {t : Change} {K : ℝ}

/-- The full record, each marginal, each two-point reference and each
marked numerator are all read from the same path. Re-expansion onto
terminal atoms uses the original conditional kernel. -/
structure Reading (z : Thread.Path H) (t : Change) (K : ℝ) : Prop where
  joint : Projection z t.atoms (fun y => C (t.p y) * t.P y)
    (fun y => C (C (t.q y)) * t.Q y) 1
  marginal : ∀ i ∈ t.legs, Projection z t.atoms (fun y => C (t.q y) * (t.pair y i).D)
    (fun y => C (C (t.q y)) * (t.pair y i).d) K
  reference : ∀ i ∈ t.legs, Projection z t.atoms
    (fun y => C (t.q y) * ((t.pair y i).U * (t.pair y i).U))
    (fun y => C (C (t.q y)) * ((t.pair y i).u * (t.pair y i).u)) K
  numerator : ∀ i ∈ t.legs, Projection z t.atoms
    (fun y => C (t.q y) * ((t.pair y i).D * (t.pair y i).U * (t.pair y i).F))
    (fun y => C (C (t.q y)) * ((t.pair y i).d * (t.pair y i).u * (t.pair y i).f)) K

theorem Reading.bound (h : Reading z t K) (k m : ℕ) (a : ℝ) :
    t.variation k m a ≤ (1 + (t.legs.card:ℝ) * (3*K)) * z.terminal k m a := by
  have h₀ := h.joint.bound k m a
  simp only [read_mul_left, one_mul] at h₀
  have hstep i (hi : i ∈ t.legs) :
      ∑ y ∈ t.atoms, t.q y * (t.pair y i).discrepancy k m a ≤ 3*K*z.terminal k m a := by
    have h₁ := Projection.weighted t.hq (h.marginal i hi) k m a
    have h₂ := Projection.weighted t.hq (h.reference i hi) k m a
    have h₃ := Projection.weighted t.hq (h.numerator i hi) k m a
    simp only [Pair.discrepancy, mul_add, sum_add_distrib]
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)
  simp only [variation, error, sum_add_distrib, mul_sum]
  rw [sum_comm (s := t.atoms) (t := t.legs)]
  exact (add_le_add h₀ (sum_le_sum hstep)).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring)

end Change
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
