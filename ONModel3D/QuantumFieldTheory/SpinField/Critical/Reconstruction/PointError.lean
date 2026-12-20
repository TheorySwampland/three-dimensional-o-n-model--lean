module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.PointValue

/-! Telescoping the real ordered product. The error from each insertion
is estimated on its exact real suffix. Only the factors to its left
are bounded by the operator norm of a spectral cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation OSReconstruction QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N} {k : ℕ}
  {i : Fin 3} {h : Reflected M (coordinateFieldMirror i)} {V : PointFamily h K}

def tailRate (A : TimeCutoff V) (t R : ℝ) : ℝ :=
  Real.exp (-A.c * Real.exp (R^2 / (16*A.B t)))

theorem vector_error (A : TimeCutoff V) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (hB : Real.sqrt (A.B t) ≤ R)
    (l : Fin (k+1) → Fin N) {τ : Fin k → ℝ} (hτ : ∀ j, t < τ j) (y : Fin k → Plane)
    (hq : A.q₀ * Real.log (Real.exp 1 + k) ≤ R^2 / A.B t) :
    ‖vector A t R k l (fun j => τ j) y - V.vector (k+1) l (points i t τ y)‖ ≤
      (k + 1 : ℝ) * R^(k+1) * tailRate A t R := by
  have htail : 0 ≤ tailRate A t R := Real.exp_nonneg _
  induction k with
  | zero =>
    have hs : Spaced i t (Fin.elim0 : Config 2 0) :=
      ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    have hzero : (Fin.elim0 : Fin 0 → Fin N) = Fin.tail l := Subsingleton.elim _ _
    have hu := A.tail Fin.elim0 (l 0) ht hs hR hq
    rw [show Fin.cons (l 0) (Fin.elim0 : Fin 0 → Fin N) = l from
      hzero.symm ▸ Fin.cons_self_tail l] at hu
    rw [vector,points_nil,Nat.cast_zero,zero_add (1 : ℝ),one_mul]
    exact hu.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hB _) htail)
  | succ k ih =>
    let x := points i t (Fin.tail τ) (Fin.tail y)
    let a := step i (τ 0 - t) (y 0)
    let w := V.vector (k+1) (Fin.tail l) x
    let u := vector A t R k (Fin.tail l) (fun j => τ j.succ) (Fin.tail y)
    let T := A.op (l 0) t R
    let S := orbit h (τ 0 - t) (y 0)
    have hs : Spaced i t x := points_spaced ht (fun j => hτ j.succ) _
    have hs' : Spaced i t (fun j => x j + a) :=
      spaced_translate hs (sub_nonneg.mpr (hτ 0).le) _
    have hq' : A.q₀ * Real.log (Real.exp 1 + k) ≤ R^2 / A.B t :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (by push_cast; linarith)) A.q₀_pos.le) hq
    have hbefore : ‖u - w‖ ≤ (k+1 : ℝ) * R^(k+1) * tailRate A t R :=
      ih _ (τ := Fin.tail τ) (fun j => hτ j.succ) _ hq'
    have hleft : ‖T (S u) - T (S w)‖ ≤ R * ((k+1 : ℝ) * R^(k+1) * tailRate A t R) := by
      rw [← map_sub,← map_sub]
      exact (T.le_opNorm _).trans (mul_le_mul (A.norm_le _ _ _ ht hR)
        ((h.translate_contraction _ _).trans hbefore) (norm_nonneg _) hR)
    have he : S w = V.vector (k+1) (Fin.tail l) (fun j => x j + a) :=
      V.translate _ (hs.positive ht) _ (sub_nonneg.mpr (hτ 0).le) _
    have hright : ‖T (S w) - V.vector (k+2) l (points i t τ y)‖ ≤
        R^(k+2) * tailRate A t R := by
      have hh := A.tail (Fin.tail l) (l 0) ht hs' hR hq
      rw [Fin.cons_self_tail] at hh
      rw [he,points_cons]
      exact hh.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hB _) htail)
    have hlink : link h ((τ 0 : ℂ) - t) (y 0) = S := by
      rw [← Complex.ofReal_sub]
      exact ContinuousLinearMap.ext (link_real h (sub_pos.mpr (hτ 0)) _)
    rw [vector,hlink]
    change ‖T (S u) - _‖ ≤ _
    rw [← sub_add_sub_cancel (T (S u)) (T (S w))]
    refine (norm_add_le _ _).trans ((add_le_add hleft hright).trans_eq ?_)
    push_cast
    ring

theorem product_error {h : Reflected M (coordinateFieldMirror 0)} {V : PointFamily h K}
    (A : TimeCutoff V) (hd : ChartDensity M K) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (hB : Real.sqrt (A.B t) ≤ R)
    (l : Fin (k+1) → Fin N) {τ : Fin k → ℝ} (hτ : ∀ j, t < τ j) (y : Section43SpatialSpace 2 k)
    (hq : A.q₀ * Real.log (Real.exp 1 + k) ≤ R^2 / A.B t) :
    ‖product A t R k l (fun j => τ j) (planes k y) - realValue K l τ y‖ ≤
      (k + 1 : ℝ) * R^(k+1) * tailRate A t R := by
  rw [product,← vacuum_points V hd l ht hτ y,← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [V.norm_vacuum,one_mul]
  exact vector_error A ht hR hB l hτ _ hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
