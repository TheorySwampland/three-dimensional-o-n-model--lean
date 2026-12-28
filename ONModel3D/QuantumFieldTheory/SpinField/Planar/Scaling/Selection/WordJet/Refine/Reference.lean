module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Wedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cancellation of the common proportionality factor using the two
reference points. A diagonal child pair compares different rounding
residues; the off-diagonal pair calibrates the actual reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

variable {R : Type*} [CommRing R] {N : RingSeminorm R} {U V A B : R} {δ : ℝ}

theorem triangle (N : RingSeminorm R) (x y z : R) :
    N (x-z) ≤ N (x-y) + N (y-z) := by
  simpa only [sub_add_sub_cancel] using map_add_le_add N (x-y) (y-z)

theorem close_bound (hN : N 1 ≤ 1) (h : N (1-U) ≤ 1/2) : N U ≤ 2 := by
  have he : N U ≤ N 1 + N (1-U) := by simpa using map_sub_le_add N 1 (1-U)
  linarith only [he, hN, h]

theorem close_product (hN : N 1 ≤ 1) (hu : N (1-U) ≤ 1/8) (hv : N (1-V) ≤ 1/8) :
    N (1-U*V) ≤ 1/2 := by
  have h := close_bound hN (hu.trans (by norm_num))
  rw [show 1-U*V = (1-U) + U*(1-V) by ring]
  exact (map_add_le_add _ _ _).trans ((add_le_add hu ((map_mul_le_mul _ _ _).trans
    (mul_le_mul h hv (apply_nonneg _ _) (by norm_num)))).trans (by norm_num))

/-- The diagonal tests may be evaluated with any fixed residue. Their
values include the common square of the parent pairing, so the comparison
does not require division by a residue-dependent scalar. -/
theorem calibrate {I : Type*} {F Y : I → R} (hN : N 1 ≤ 1)
    (h₂ : ∀ v, N (v+v) = 2 * N v) (o d : I)
    (hb : ∀ i, N (1-F i) ≤ 1/2) (hv : N (1-V) ≤ 1/2)
    (hs : ∀ i, N (F i * F i - Y i) ≤ δ)
    (ht : ∀ i, N (Y i - Y o) ≤ δ)
    (hx : N (V*V - F o * F d) ≤ δ) (i : I) :
    N (F i - V) ≤ 10 * δ := by
  have h₀ (j : I) : N (F j - F o) ≤ 3 * δ := by
    have he : N (Y o - F o * F o) ≤ δ := by
      rw [← neg_sub, map_neg_eq_map]
      exact hs o
    have h₁ := (triangle N _ (Y j) _).trans (add_le_add (hs j) (ht j))
    exact (cancel_root h₂ (hb j) (hb o)).trans
      ((triangle N _ (Y o) _).trans ((add_le_add h₁ he).trans_eq (by ring)))
  have h₁ : N (F o * F d - F o * F o) ≤ 2 * (3 * δ) := by
    rw [← mul_sub]
    exact (map_mul_le_mul _ _ _).trans
      (mul_le_mul (close_bound hN (hb o)) (h₀ d) (apply_nonneg _ _) (by norm_num))
  have h₂' := (cancel_root h₂ hv (hb o)).trans
    ((triangle N _ (F o * F d) _).trans (add_le_add hx h₁))
  rw [← neg_sub, map_neg_eq_map] at h₂'
  exact (triangle N _ (F o) _).trans ((add_le_add (h₀ i) h₂').trans_eq (by ring))

/-- Work in units where V and U are the child and parent roots.
The first error is the contracted antisymmetric tensor; the second
is the calibrated scalar discrepancy. -/
theorem calibrated_error (hN : N 1 ≤ 1)
    (hu : N (1-U) ≤ 1/2) (hv : N (1-V) ≤ 1/2) (hb : N (1-B) ≤ 1/2)
    (hc : N (U*A - V*B) ≤ δ) {X Y F G : R} (hx : V * X = F) (hy : U * Y = G) :
    N (X-Y) ≤ 16 * N (F*B-G*A) + (8*δ) * N G := by
  have h₁ : N (U * (F*B-G*A)) ≤ 2 * N (F*B-G*A) :=
    (map_mul_le_mul _ _ _).trans
      (mul_le_mul_of_nonneg_right (close_bound hN hu) (apply_nonneg _ _))
  have h₂ : N ((U*A-V*B)*G) ≤ δ * N G :=
    (map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_right hc (apply_nonneg _ _))
  have he : B * (U * (V * (X-Y))) = U * (F*B-G*A) + (U*A-V*B)*G := by
    rw [← hx, ← hy]
    ring
  have h₃ := (map_add_le_add N _ _).trans (add_le_add h₁ h₂)
  rw [← he] at h₃
  linarith only [cancel_near_one hv (X-Y), cancel_near_one hu (V * (X-Y)),
    cancel_near_one hb (U * (V * (X-Y))), h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
