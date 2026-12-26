module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Divisibility.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Angle

/-! The first word is constant in the d positive labels. Perturb one
coefficient in the right half-plane, leaving purely imaginary weights
of total mass zero on all other insertions. The phase condition kills
every term with at least three insertions of the zero-mass direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open Stable
open scoped ComplexConjugate

variable {I J : Type} [Fintype J] {F : Data I}

theorem difference_zero (hs : Symmetric F) (x : J → I) {d : ℕ} {N M : List I} {b : ℝ}
    (hb : 0 < b) (hc : ∀ u : Fin d → J, F (List.ofFn (x ∘ u)) N = (b : ℂ))
    (hh : ∀ c : J → ℂ, (∀ i, 0 ≤ (c i).re) →
      0 ≤ (eval F x c [] M (d+1) * conj (eval F x c [] N d)).re)
    (y : J) (g : J → ℝ) (hg : ∑ i, g i = 0) {j : ℕ} (hj : 3 ≤ j) (hjd : j ≤ d+1) :
    eval F x (fun i => (g i : ℂ)) (List.replicate (d+1-j) (x y)) M j = 0 := by
  classical
  let A (k : ℕ) : ℂ := ((d+1).choose k : ℂ) * (Complex.I^(d+1-k) *
    eval F x (fun i => (g i : ℂ)) (List.replicate k (x y)) M (d+1-k))
  have hphase (z : ℂ) (hz : 0 ≤ z.re) :
      0 ≤ ((∑ k ∈ Finset.range (d+2), A k * z^k) * conj (z^d)).re := by
    let c (i : J) : ℂ := Complex.I * (g i : ℂ) + if i = y then z else 0
    have hp (i : J) : 0 ≤ (c i).re := by
      by_cases h : i = y <;> simp [c,h,hz]
    have hsum : ∑ i, c i = z := by
      simp only [c,Finset.sum_add_distrib,← Finset.mul_sum,← Complex.ofReal_sum,hg,
        Complex.ofReal_zero,mul_zero,zero_add,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have he : eval F x c [] M (d+1) = ∑ k ∈ Finset.range (d+2), A k * z^k := by
      unfold c
      rw [eval_add_single hs x (fun i => Complex.I * (g i : ℂ)) y z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [List.append_nil,eval_smul]
      exact (mul_assoc _ _ _).symm
    have h := hh c hp
    rw [he,eval_const F x c N d hc,hsum,map_mul,Complex.conj_ofReal,← mul_assoc,
      mul_comm _ (b:ℂ),Complex.re_ofReal_mul] at h
    exact (mul_nonneg_iff_of_pos_left hb).mp h
  have hzero := angle_zero A hphase (d+1-j) (by omega)
  have hpos : ((d+1).choose (d+1-j) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le _ _)).ne'
  unfold A at hzero
  rw [show d+1-(d+1-j) = j by omega] at hzero
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hpos)).resolve_left
    (pow_ne_zero j Complex.I_ne_zero)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top
