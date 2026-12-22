module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Overshoot
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restart after each unmarked, surviving exit as in height/cone.md (5)–(6).
The state can retain the full history. The only deterministic bound on the
number of restarts uses the minimum radial expansion, not an upper bound
on jump lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone

open Filter MeasureTheory
open scoped ENNReal Topology

variable {X Ω : Type*} [MeasurableSpace Ω] {Φ : ℝ → ℝ} {r l B C D ξ Q : ℝ}

/-- Choose the exit multiplier before the initial radius is specified. -/
theorem exists_multiplier (hξ : 0 < ξ) (C : ℝ) :
    ∃ B : ℝ, 8 ≤ B ∧ 2 * C * B ^ (-ξ) ≤ 1 / 2 := by
  have ht : Tendsto (fun x : ℝ => 2 * C * x ^ (-ξ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hξ).const_mul (2 * C)
  exact ((eventually_ge_atTop 8).and (ht.eventually (ge_mem_nhds (by norm_num)))).exists

/-- Data for an exit at the current scale. The exit measure already
excludes paths that ring or die before the exit. The next state may
depend on the whole path, even at a common exit radius. -/
structure Restart (X Ω : Type*) [MeasurableSpace Ω] where
  radius : X → ℝ
  exit : X → Measure Ω
  next : X → Ω → X

namespace Restart

variable {P : Restart X Ω}

/-- The second inequality of growth/cone.md (4) at each scale tested.
No regularity below the chosen starting radius is used. -/
structure Tail (P : Restart X Ω) (Φ : ℝ → ℝ) (r B C : ℝ) : Prop where
  measurable : ∀ x, r ≤ P.radius x → B * P.radius x ≤ 1 →
    AEMeasurable (fun w => P.radius (P.next x w)) (P.exit x)
  outside : ∀ x, r ≤ P.radius x → B * P.radius x ≤ 1 →
    ∀ᵐ w ∂P.exit x, B * P.radius x ≤ P.radius (P.next x w)
  bound : ∀ x, r ≤ P.radius x → B * P.radius x ≤ 1 → ∀ t, B * P.radius x ≤ t →
    P.exit x {w | t ≤ P.radius (P.next x w)} ≤
      ENNReal.ofReal (C * Real.sqrt (Φ (P.radius x) * Φ (B * P.radius x)) / Φ t)

/-- One contraction in the weight of the actual landing point. -/
theorem Tail.contract (h : P.Tail Φ r B C) (hs : Scale Φ) (hr : 0 < r)
    (hB : 1 ≤ B) (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hb : 2 * C * B ^ (-ξ) ≤ 1 / 2)
    (x : X) (hx : r ≤ P.radius x) (hx' : B * P.radius x ≤ 1) :
    (∫⁻ w, ENNReal.ofReal (weight Φ ξ (P.radius (P.next x w))) ∂P.exit x) ≤
      ENNReal.ofReal (1 / 2 * weight Φ ξ (P.radius x)) :=
  (hs.overshoot hξ (hr.trans_le hx) hB hx' hC (h.measurable x hx hx')
    (h.outside x hx hx') (h.bound x hx hx')).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb
        (hs.weight_pos (hr.trans_le hx) ξ).le))

private theorem step_cost (hs : Scale Φ) (hl : 0 < l) (hB : 1 ≤ B) (hd : B * l ≤ 1)
    (hξ : 0 ≤ ξ) (hD : 0 ≤ D) (hQ : 2 * D * Real.sqrt (Φ 1) ≤ Q) :
    D * Real.sqrt (Φ l * Φ (B * l)) ≤ Q * (1 / 2 * weight Φ ξ l) := by
  have hw := Scale.sqrt_le_weight hξ hl ((le_mul_of_one_le_left hl.le hB).trans hd) Φ
  have he := Real.sqrt_le_sqrt (hs.mono (mul_pos (zero_lt_one.trans_le hB) hl) hd)
  rw [Real.sqrt_mul (hs.pos hl).le]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hw he (Real.sqrt_nonneg _) (hs.weight_pos hl ξ).le) hD).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hQ (hs.weight_pos hl ξ).le]

private theorem terminal_cost (hs : Scale Φ) (hB : 1 ≤ B) (hl : 1 < B * l)
    (hξ : 0 ≤ ξ) (hQ : 0 ≤ Q) (hq : B ≤ Q * Real.sqrt (Φ 1)) :
    1 ≤ Q * weight Φ ξ l := by
  have hb := zero_lt_one.trans_le hB
  have ht := hs.terminal hξ hB ((div_le_iff₀ hb).mpr (by rw [mul_comm]; exact hl.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hQ)
  rw [← mul_div_assoc, le_div_iff₀ hb, one_mul]
  exact hq

/-- A cost paid at a stopped path is controlled by its first step and
the identical cost at the next state. The natural index is a bound on
the remaining number of exits, never a rounding of the actual radius. -/
theorem Tail.iterate (h : P.Tail Φ r B C) (hs : Scale Φ) (hr : 0 < r)
    (hB : 1 < B) (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hb : 2 * C * B ^ (-ξ) ≤ 1 / 2)
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hterm : B ≤ Q * Real.sqrt (Φ 1))
    (hcost : 2 * D * Real.sqrt (Φ 1) ≤ Q)
    (F : X → ℝ≥0∞)
    (hend : ∀ x, r ≤ P.radius x → 1 < B * P.radius x → F x ≤ 1)
    (hstep : ∀ x, r ≤ P.radius x → B * P.radius x ≤ 1 →
      F x ≤ ENNReal.ofReal (D * Real.sqrt (Φ (P.radius x) * Φ (B * P.radius x))) +
        ∫⁻ w, F (P.next x w) ∂P.exit x)
    (x : X) (hx : r ≤ P.radius x) :
    F x ≤ ENNReal.ofReal (Q * weight Φ ξ (P.radius x)) := by
  have hp := zero_lt_one.trans hB
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / r) hB
  have hx' : 1 < B ^ n * P.radius x :=
    ((div_lt_iff₀ hr).mp hn).trans_le (mul_le_mul_of_nonneg_left hx (by positivity))
  clear hn
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_mul] at hx'
    have he := hx'.trans_le (le_mul_of_one_le_left (hr.trans_le hx).le hB.le)
    exact (hend x hx he).trans (ENNReal.one_le_ofReal.mpr (terminal_cost hs hB.le he hξ hQ hterm))
  | succ n ih =>
    rcases le_or_gt (B * P.radius x) 1 with hd | hd
    · have hw := (hs.weight_pos (hr.trans_le hx) ξ).le
      refine (hstep x hx hd).trans ?_
      have hi : (∫⁻ w, F (P.next x w) ∂P.exit x) ≤
          ENNReal.ofReal (Q * (1 / 2 * weight Φ ξ (P.radius x))) := by
        rw [ENNReal.ofReal_mul hQ]
        refine le_trans ?_ (mul_le_mul_right (h.contract hs hr hB.le hξ hC hb x hx hd) _)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono_ae
        filter_upwards [h.outside x hx hd] with w hw'
        have hnext := hx.trans ((le_mul_of_one_le_left (hr.trans_le hx).le hB.le).trans hw')
        rw [← ENNReal.ofReal_mul hQ]
        refine ih _ hnext ?_
        rw [pow_succ, mul_assoc] at hx'
        exact hx'.trans_le (mul_le_mul_of_nonneg_left hw' (by positivity))
      have hs' := step_cost hs (hr.trans_le hx) hB.le hd hξ hD hcost
      refine (add_le_add (ENNReal.ofReal_le_ofReal hs') hi).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    · exact (hend x hx hd).trans (ENNReal.one_le_ofReal.mpr
        (terminal_cost hs hB.le hd hξ hQ hterm))

end Restart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone
end
