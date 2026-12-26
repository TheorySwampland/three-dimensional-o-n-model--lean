module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Frame
import Mathlib.Tactic

/-! Move a translation average across the pairing with the representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Typical (cube cube_card double_sum)

namespace Weight

variable {Ω T : Type} [AddCommGroup T] [Fintype T]

def smooth (p : Site →+ T) (k : ℕ) (b : Ω → T → ℝ) (σ : Ω) (i : T) :=
  ((cube k).card : ℝ)⁻¹ * ∑ x ∈ cube k, b σ (i + p x)

def flat (b : Ω → T → ℝ) (σ : Ω) (_ : T) :=
  (Fintype.card T : ℝ)⁻¹ * ∑ i, b σ i

omit [Fintype T] in
theorem smooth_one (p : Site →+ T) (b : Ω → T → ℝ) : smooth p 1 b = b := by
  have h : cube 1 = {0} := by
    ext x
    rw [Typical.mem_cube, mem_singleton]
    constructor
    · intro h
      funext j
      have := h j
      change x j = 0
      omega
    · rintro rfl
      simp
  funext σ i
  simp [smooth, h]

omit [Fintype T] in
theorem smooth_double (p : Site →+ T) (k : ℕ) (b : Ω → T → ℝ) (σ : Ω) (i : T) :
    smooth p (2*k) b σ i =
      ((cube 2).card : ℝ)⁻¹ * ∑ j ∈ cube 2, smooth p k b σ (i + p (k • j)) := by
  simp only [smooth, double_sum _ k, map_add, add_assoc, ← mul_sum, cube_card]
  rw [mul_pow, Nat.cast_mul, mul_inv, mul_assoc]

omit [Fintype T] in
theorem continuous_smooth [TopologicalSpace Ω] (p : Site →+ T) (k : ℕ)
    {b : Ω → T → ℝ} (hb : Continuous b) : Continuous (smooth p k b) :=
  continuous_pi fun _ => continuous_const.mul
    (continuous_finsetSum _ fun _ _ => (continuous_apply _).comp hb)

theorem flat_eq (b : Ω → T → ℝ) (σ : Ω) (i : T) :
    flat b σ i = ((univ : Finset T).card : ℝ)⁻¹ * ∑ x, b σ (i + x) := by
  rw [flat, card_univ, ← Equiv.sum_comp (Equiv.addLeft i) (b σ)]
  rfl

variable [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω} {p : Site →+ T}
  {h C J : ℝ} {b b' : Ω → T → ℝ}

theorem Frame.average (F : Frame μ p h C J) (hb : Continuous b)
    {I : Type} {A : Finset I} (hA : A.Nonempty) (d : I → T)
    (he : ∀ σ i, b' σ i = (A.card : ℝ)⁻¹ * ∑ j ∈ A, b σ (i + d j))
    {r : ℝ} (hc : ∀ j ∈ A, |F.pair b (d j) - F.pair b 0| ≤ r) :
    |F.pair b 0| ≤ r + |F.pair b' 0| := by
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have he' : F.pair b' 0 = (A.card : ℝ)⁻¹ * ∑ j ∈ A, F.pair b (d j) := by
    rw [pair]
    simp only [pair, add_zero]
    rw [← integral_finsetSum A (fun j _ => F.pair_integrable hb (d j)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with σ
    simp only [he, mul_assoc, sum_mul, ← mul_sum]
    rw [sum_comm]
  have hd : |F.pair b' 0 - F.pair b 0| ≤ r := by
    rw [he', show (A.card : ℝ)⁻¹ * (∑ j ∈ A, F.pair b (d j)) - F.pair b 0 =
      (A.card : ℝ)⁻¹ * ∑ j ∈ A, (F.pair b (d j) - F.pair b 0) by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ ha.ne']]
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hc).trans_eq
      (by rw [sum_const, nsmul_eq_mul]))
  rw [abs_sub_comm] at hd
  have ht := abs_add_le (F.pair b 0 - F.pair b' 0) (F.pair b' 0)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add hd le_rfl)

end Weight


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
