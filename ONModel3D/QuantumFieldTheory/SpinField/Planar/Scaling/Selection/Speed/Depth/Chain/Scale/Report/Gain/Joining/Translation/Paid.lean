module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Stamp

/-! A complex attached expansion controls both its uncut value and the error after dropping late terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open Filter
open scoped Classical Topology

open Finset Shield.Frontier.Letter
open Real (exp)

/-- The kept sets H can vary with the history. Terminal errors include any residual
normalization, and the untruncated continuation still uses the original weights. -/
inductive Paid (B y : ℝ) : ℕ → ℝ → ℂ → ℂ → Prop
  | terminal {n : ℕ} {x z : ℂ} (hx : ‖x‖ ≤ B) (hz : y*‖x-z‖ ≤ B) :
    Paid B y n 0 x z
  | next {I : Type} {S R H : Finset I} {E : I → Finset I} {w : I → ℂ} {m : I → ℕ}
      {v r t : ℝ} {n : ℕ} {x z : ℂ} {f g : Finset I → ℂ}
      (ha : Anchored S R E (stamp H y w) m v (r*n))
      (ht : t ≤ 1)
      (hx : x = ∑ V ∈ S.powerset with Attached E R V, (∏ i ∈ V, w i) * f V)
      (hz : z = ∑ V ∈ S.powerset with Attached E R V, (∏ i ∈ V, w i) * saved H V (g V))
      (rest : ∀ V ∈ S.powerset, Attached E R V →
        Paid B y (n + ∑ i ∈ V, m i) t (f V) (g V)) :
      Paid B y n (r+t) x z

variable {B y t : ℝ} {n : ℕ} {x z : ℂ}

theorem Paid.expansion (h : Paid B y n t x z) (hy : 1 ≤ y) :
    Expansion B n t ‖x‖ ∧ Expansion B n t (y*‖x-z‖) := by
  have hp : 0 ≤ y := zero_le_one.trans hy
  induction h with
  | terminal hx hz =>
    exact ⟨.terminal ((abs_norm _).trans_le hx),
      .terminal ((abs_of_nonneg (mul_nonneg hp (norm_nonneg _))).trans_le hz)⟩
  | @next I S R H E w m v r t n x z f g ha ht hx hz _ ih =>
    constructor
    · refine .next (y := fun V => ‖f V‖) (stamp_nonneg H w hy) ha ht ?_
        (fun V hv hV => (ih V hv hV).1)
      rw [abs_norm,hx]
      refine (norm_sum_le ..).trans (sum_le_sum fun V _ => ?_)
      rw [norm_mul,abs_norm]
      exact mul_le_mul_of_nonneg_right (stamp_prod H w hy V) (norm_nonneg _)
    refine .next (y := fun V => costAt H V y (f V) (g V)) (stamp_nonneg H w hy) ha ht ?_ ?_
    · rw [abs_of_nonneg (mul_nonneg hp (norm_nonneg _)),hx,hz,← sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) hp).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun V _ => stamp_error H w hy V _ _
    intro V hv hV
    rw [costAt]
    split
    · exact (ih V hv hV).2
    exact (ih V hv hV).1

theorem Paid.bound (h : Paid B y n t x z) (hy : 1 ≤ y) (hb : 0 ≤ B) :
    ‖x‖ ≤ B * exp (t*n) ∧ y * ‖x-z‖ ≤ B * exp (t*n) := by
  obtain ⟨ha,hb'⟩ := h.expansion hy
  exact ⟨(le_abs_self _).trans (ha.bound hb),(le_abs_self _).trans (hb'.bound hb)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
