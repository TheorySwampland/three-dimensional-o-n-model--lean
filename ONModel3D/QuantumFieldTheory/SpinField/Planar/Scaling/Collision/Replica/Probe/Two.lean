module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Edge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Two.Remaining

/-! Extract the first positive probe. Only its direct partner followed
by the remaining direct pair contributes two factors G. All other
choices pay at least one factor r². -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Frame

open NonGaussian.Bridge

private theorem combine {G q x m : ℝ} (hG : 0 ≤ G) (hq : 0 ≤ q) (hm : 0 ≤ m) (hx : x ≤ m) :
    (G + q) * ((G + q) * x + m * q) + (q * (q * x + m * q) + m * (G + q) * q) ≤
      G ^ 2 * x + 8 * m * (G + q) * q := by
  have hu := mul_le_mul_of_nonneg_right hx (mul_nonneg (add_nonneg hG hq) hq)
  have hv := mul_nonneg (mul_nonneg hm hG) hq
  have hw := mul_nonneg hm (sq_nonneg q)
  linear_combination 2 * hu + 4 * hv + 3 * hw

variable {I E : Type} [Fintype I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
    {v a b : I → ℝ} {hv : 0 ≤ v} {r : ℝ} {P N : List (Bool × I)} {S : Set I}

theorem two (h : Frame g v hv a b r P N S) {i j k l : Bool × I} {G : ℝ}
    (hi : i.2 ∈ S) (hj : j.2 ∈ S) (hk : k.2 ∈ S) (hl : l.2 ∈ S) (hG : 0 ≤ G)
    (hij : response (double g v hv) 1 i j ≤ G + r ^ 2)
    (hkl : response (double g v hv) 1 k l ≤ G + r ^ 2)
    (hil : response (double g v hv) 1 i l ≤ r ^ 2)
    (hkj : response (double g v hv) 1 k j ≤ r ^ 2) :
    physical g v (i :: k :: P) (j :: l :: N) ≤ G ^ 2 * physical g v P N +
      mass g v * (8 * ((P.length + N.length + 3).factorial : ℝ)) *
        load a b P N * (G + r ^ 2) * r ^ 2 := by
  let M := mass g v * ((P.length + N.length + 3).factorial : ℝ) * load a b P N
  have hu : mass g v * ((P.length + N.length + 1).factorial : ℝ) * load a b P N ≤ M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (mass_pos g v).le) h.load_nonneg
  have hx := h.old_le_sum.trans hu
  have hm := (physical_nonneg g hv P N).trans hx
  have pair {x y : Bool × I} {c : ℝ} (hx : x.2 ∈ S) (hy : y.2 ∈ S)
      (hc : response (double g v hv) 1 x y ≤ c) :
      physical g v (x :: P) (y :: N) ≤ c * physical g v P N + M * r ^ 2 :=
    (h.one hx hy).trans (add_le_add
      (mul_le_mul_of_nonneg_right hc (physical_nonneg g hv P N))
      (mul_le_mul_of_nonneg_right hu (sq_nonneg r)))
  have H := remove g hv i (k :: P) (j :: l :: N)
  rw [Removal.mark_cons, Removal.mark_cons] at H
  have H₁ := mul_le_mul hij (pair hk hl hkl) (physical_nonneg g hv _ _) (add_nonneg hG (sq_nonneg r))
  have H₂ := mul_le_mul hil (pair hk hj hkj) (physical_nonneg g hv _ _) (sq_nonneg r)
  have H₃ := h.remaining hi hj hk hl hG hkl hkj
  refine (H.trans (add_le_add H₁ (add_le_add H₂ H₃))).trans
    ((combine hG (sq_nonneg r) hm hx).trans_eq ?_)
  unfold M
  ac_rfl

theorem two_zero (h : Frame g v hv a b r P N S) {i j k l : Bool × I}
    (hi : i.2 ∈ S) (hj : j.2 ∈ S) (hk : k.2 ∈ S) (hl : l.2 ∈ S)
    (hij : response (double g v hv) 1 i j ≤ r ^ 2)
    (hkl : response (double g v hv) 1 k l ≤ r ^ 2)
    (hil : response (double g v hv) 1 i l ≤ r ^ 2)
    (hkj : response (double g v hv) 1 k j ≤ r ^ 2) :
    physical g v (i :: k :: P) (j :: l :: N) ≤
      mass g v * (8 * ((P.length + N.length + 3).factorial : ℝ)) * load a b P N * r ^ 4 := by
  have H := h.two hi hj hk hl (G := 0) le_rfl (by rwa [zero_add]) (by rwa [zero_add]) hil hkj
  simpa only [zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_assoc, ← pow_add] using H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Frame
