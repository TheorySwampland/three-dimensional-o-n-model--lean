module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Atomic
import Mathlib.Tactic

/-! Taking fractional powers of the partition function and canceling after the continuum limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {N L : ℕ+} {P : Type} [Fintype P] [DecidableEq P] {m p : ℕ}

theorem power_le {a z : ℝ} {n : ℕ} (hn : 0 < n) (ha : 0 ≤ a)
    (h : a ^ n ≤ |z|) (d : ℕ) :
    a ^ d ≤ |z| ^ ((d : ℝ) / n) := by
  refine le_trans ?_ (Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity : (0 : ℝ) ≤ d / (n : ℝ)))
  rw [← Real.rpow_natCast_mul ha, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0),
    Real.rpow_natCast]

theorem cancel_partition {a z f h B : ℝ} {n d : ℕ} (hn : 0 < n) (hd : 2*d ≤ n)
    (hz : 0 < z) (hf : 0 ≤ f) (hh : h ≤ B * z ^ ((2 * (d : ℝ)) / n))
    (ha : |a * z| ≤ h * |z| ^ (((n-2*d : ℕ) : ℝ) / n) * f) :
    |a| ≤ B * f := by
  rw [abs_mul, abs_of_pos hz] at ha
  have he : (2 * (d : ℝ)) / n + ((n-2*d : ℕ) : ℝ) / n = 1 := by
    rw [← add_div, Nat.cast_sub hd, Nat.cast_mul, Nat.cast_ofNat, add_sub_cancel,
      div_self (by positivity)]
  refine (mul_le_mul_iff_left₀ hz).mp (ha.trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) hf).trans_eq ?_
  rw [mul_assoc B, ← Real.rpow_add hz, he, Real.rpow_one, mul_right_comm]

theorem residual_le (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ)
    (h : (Diagonal.D L β x w ^ L.val).trace ≤
      (Diagonal.total (L := L) β x w (fun _ => 1)) ^ 2) (d : ℕ) :
    ‖Diagonal.Q L β x w‖ ^ d ≤
      |Diagonal.total (L := L) β x w (fun _ => 1)| ^ ((d : ℝ) / L.val) := by
  refine power_le L.pos (norm_nonneg _) ?_ d
  rw [← sq_le_sq₀ (by positivity) (abs_nonneg _), sq_abs, ← pow_mul, Nat.mul_comm,
    pow_mul, ← Diagonal.norm_D]
  exact (norm_pow_le_trace (Diagonal.D_psd L β x w) L.pos).trans h

theorem atomic_power (β : ℝ) (x : P → Spin N) (w : P → ℝ) (hm : 0 < m) (hp : 0 < p)
    (rev : Bool) (b : ZMod L.val) (s : Fin m → Diagonal.Site L)
    (k q : Fin m → ℕ) (i : Fin N)
    (hlen : ∑ j, Diagonal.span p (k j) (q j) = L.val)
    (hpos : ∀ j, Diagonal.level rev (s j) = b + ↑(∑ l ∈ Finset.Iio j, Diagonal.span p (k l) (q l)) + ↑(2*p))
    (hq : ∀ j, 2*p ≤ q j)
    (h : (Diagonal.D L β x w ^ L.val).trace ≤ (Diagonal.total (L := L) β x w (fun _ => 1)) ^ 2) :
    |Diagonal.total β x w (fun σ => ∏ j, delta rev (s j) (k j) i σ)| ≤
      (Diagonal.D L β x w ^ (p*m)).trace *
        |Diagonal.total (L := L) β x w (fun _ => 1)| ^
          (((L.val - 2*(p*m) : ℕ) : ℝ)/L.val) * ∏ j, (2 * (k j : ℝ) / p) ^ k j := by
  rw [← Nat.mul_assoc 2 p m]
  refine (atomic β x w hm hp rev b s k q i hlen hpos hq).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (residual_le L β x w h _)
    ((Diagonal.D_psd L β x w).pow _).trace_nonneg) (prod_nonneg fun _ _ => by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
