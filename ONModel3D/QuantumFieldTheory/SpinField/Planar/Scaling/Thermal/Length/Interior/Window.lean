module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Interior
import Mathlib.Tactic.FieldSimp

/-! Choose a full intermediate cube including when the destination
is at a corner of the target. The two restricted row averages then
propagate a lower bound without losing a power of the axial value. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior

open Arrival NonGaussian.Bridge StatisticalMechanics.PhaseDiagram.Pressure

variable {x y : Site} {r s t : ℕ}

theorem middle (hs : s ≤ t) (hr : s ≤ r) (hx : x ∈ box (3*t)) (hy : y ∈ box (3*t))
    (hxy : y-x ∈ box (r+2*s)) :
    ∃ u : Site, ∀ w ∈ box s, u+w ∈ box (3*t) ∧ u+w-x ∈ box (r+s) ∧
      u+w-y ∈ box (3*s) := by
  let u : Site := fun k => max (-3*(t:ℤ)+s) (max (x k - r) (y k - 2*s))
  refine ⟨u,fun w hw => ?_⟩
  simp only [box_mem_iff,Pi.sub_apply,Pi.add_apply] at hx hy hxy hw ⊢
  have hu (k : Fin 3) := And.intro (hx k) (And.intro (hy k) (And.intro (hxy k) (hw k)))
  refine ⟨fun k => ?_,fun k => ?_,fun k => ?_⟩ <;> have := hu k <;> unfold u <;> omega

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {F : Site → I} {a b : I} {q : I → ℝ}
    {d A K M : ℝ}

omit [DecidableEq I] in
private theorem average {c : ℝ}
    (h : ∀ w ∈ box s, c ≤ response G q a (F w)) :
    c ≤ (∑ w ∈ box s, response G q a (F w)) / (box s).card := by
  have hp : 0 < ((box s).card : ℝ) := by rw [box_card]; positivity
  rw [le_div_iff₀ hp,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum h

theorem join (hA : 0 < A) (hd : 0 < d) (hK : 0 < K) (hM : 0 < M)
    (hf : Set.InjOn F (box s)) (hq : ∀ x ∈ box s, q (F x) = 1)
    (hl : ∀ x ∈ box s, ∀ y ∈ box s, A / 2 ≤ response G q (F x) (F y))
    (hu : ∀ y ∈ box s, (∑ x ∈ box s, response G q (F x) (F y)) ≤ M)
    (hm : M / (box s).card ≤ K*A)
    (ha : ∀ w ∈ box s, d*A ≤ response G q a (F w))
    (hb : ∀ w ∈ box s, A / 2 ≤ response G q b (F w)) :
    d / (64 * K^2) * A ≤ response G q a b := by
  have h := product_connect G (half_pos hA) hM (box s) F hf hq hl hu a b
  rw [product_eq] at h
  apply le_of_mul_le_mul_left _ (show 0 < 16 * (K*A)^2 by positivity)
  calc
    _ = A / 2 * (d*A * (A / 2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (average G ha) (average G hb) (by positivity)
        ((mul_pos hd hA).le.trans (average G ha))) (half_pos hA).le
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (by norm_num))
      (response_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior
