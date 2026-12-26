module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Tangent

/-! An exponential test for the thermodynamically tilted flow. Applying the
tangent inequality of the exponential twice is the entropy comparison with
the doubled shift in centerstep/transfer.md (4)–(5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Moderate.Exchange (tableGain tableRatio one_le_tableRatio)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {w : V → ℝ}

/-- The ordinary flow tilted by the doubled current normalizes back to
the ordinary partition after subtracting its gain. -/
theorem Z_adjust (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) :
    Z u v J t w * Real.exp (-tableGain u v J t w) = Z u v J 0 w := by
  have hp := zero_lt_one.trans_le (one_le_tableRatio (u := u) (v := v) h.strength t w)
  rw [Z_zero, Z, tableGain, Real.exp_neg, Real.exp_log hp, mul_assoc, mul_inv_cancel₀ hp.ne',
    mul_one]

theorem Z_le_shift (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) :
    Z u v J 0 w ≤ Z u v J t w := by
  rw [Z_zero, Z]
  exact le_mul_of_one_le_right (Moderate.Coupling.tableSum_pos _).le
    (one_le_tableRatio h.strength _ _)

omit [Fintype V] [DecidableEq V] in
theorem current_double (t : E → ℝ) (m : Flow E) :
    current (fun e => 2 * t e) m = 2 * current t m := by
  rw [current, current, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold bias
  split <;> ring

theorem exponential_test (r x a c : ℝ) :
    Real.exp r * (2 * x - (a + c) + 2) ≤
      Real.exp (2 * x) * Real.exp (-c) + Real.exp (2 * r) * Real.exp (-a) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x - r - c)) (Real.exp_pos r).le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r - a)) (Real.exp_pos r).le
  rw [← Real.exp_add, show r + (2*x - r - c) = 2*x + -c by ring, Real.exp_add] at h₁
  rw [← Real.exp_add, show r + (r - a) = 2*r + -a by ring, Real.exp_add] at h₂
  linarith only [h₁, h₂]

/-- A majorant of the ordinary exponential moment gives a first moment
under the shifted law. The normalization of the majorant is arbitrary. -/
theorem test (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w)
    {f g : Flow E → ℝ} {A B C : ℝ}
    (hf : HasSum (fun m => term u v J t w m * f m) (A * Z u v J t w))
    (hr : ∀ m, term u v J 0 w m * Real.exp (2 * f m) ≤ g m)
    (hg : HasSum g B) (hB : B ≤ Real.exp C * Z u v J 0 w) :
    2 * A ≤ tableGain u v J (fun e => 2 * t e) w + C := by
  let s := fun e => 2 * t e
  let a := tableGain u v J s w
  have hz := hasSum_term u v J t hw
  have hl := ((hf.mul_left 2).sub (hz.mul_left (a + C))).add (hz.mul_left 2)
  have hm := (hg.mul_right (Real.exp (-C))).add
    ((hasSum_term u v J s hw).mul_right (Real.exp (-a)))
  have hu := hasSum_le (hf := hl) (hg := hm) (fun m => by
    have hi := mul_le_mul_of_nonneg_left (exponential_test (current t m) (f m) a C)
      (term_nonneg h 0 hw m)
    have hj := mul_le_mul_of_nonneg_right (hr m) (Real.exp_pos (-C)).le
    rw [term_tilt u v J t, term_tilt u v J s, current_double]
    linarith only [hi, hj])
  have h₁ : B * Real.exp (-C) ≤ Z u v J 0 w := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact hB
  have h₂ : Z u v J s w * Real.exp (-a) = Z u v J 0 w := Z_adjust h s w
  change 2 * A ≤ a + C
  refine le_of_mul_le_mul_right ?_ (Z_pos h t w)
  linarith only [hu, h₁, h₂, Z_le_shift h t w]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
