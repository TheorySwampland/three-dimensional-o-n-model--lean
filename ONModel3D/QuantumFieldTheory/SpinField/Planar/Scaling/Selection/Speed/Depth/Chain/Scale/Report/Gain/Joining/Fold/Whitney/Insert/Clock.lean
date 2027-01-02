module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two visits see comparable logarithmic windows. Their common lower cutoff fits the true panels at the lower visit and its successor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1200000

open Filter Asymptotics Finset Real
open Meet (PositiveScale depth lower_depth window)
open Meet.Weight (actual)
open Lag.Recenter (Span)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {g : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ}
    {s j : σ → ℕ} {S : ℕ → ℕ}

theorem times (h : Span f g w b s j) (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n) :
    ∀ᶠ u in f, window w (s u-j u) ≤ 2*window w (s u) ∧
      window w (s u) ≤ 4*window w (s u-j u) := by
  let r := (2*((b:ℝ)+2))⁻¹
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [h.interior hw hJ,h.length hw,h.visit.eventually hw.pos,
    (h.earlier hw hJ).eventually hw.pos,
    h.visit.eventually (hw.window_top.eventually_ge_atTop (4*log 4)),
    h.visit.eventually (hJ.growth hw hu (by norm_num) hn hr 1)] with u hi hl hs ht he hg
  have hd : Nat.dist (s u) (s u-j u) ≤ j u := by unfold Nat.dist; omega
  have hx : r * Nat.dist (s u) (s u-j u) ≤ window w (s u)/2 := by
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hd).trans hl) hr.le).trans_eq ?_
    change (2*((b:ℝ)+2))⁻¹ * (((b:ℝ)+2)*window w (s u)) = _
    rw [mul_inv,← mul_assoc,mul_assoc _ _ ((b:ℝ)+2),inv_mul_cancel₀ (by positivity)]
    ring
  obtain ⟨h₁,h₂⟩ := hg (s u-j u) (by rw [one_mul]; exact Nat.cast_le.mpr (hd.trans hi))
  have hy := Real.log_le_log ht h₁
  have hz := Real.log_le_log hs h₂
  rw [Real.log_mul (by positivity) (exp_pos _).ne',Real.log_mul (by norm_num) hs.ne',
    Real.log_exp] at hy
  rw [Real.log_mul (by positivity) (exp_pos _).ne',Real.log_mul (by norm_num) ht.ne',
    Real.log_exp] at hz
  unfold window at *
  constructor <;> linarith only [he,hx,hy,hz]

theorem capacity (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hS : J ≤ fun t => (Actual.Integrability.cap S t:ℝ)) (B : ℕ) :
    ∀ᶠ t in g, ∀ i : ℤ, i.natAbs ≤ 1 →
      ⌈exp (B*window w t)⌉₊ ≤ S (move i t) := by
  have hh := (hJ.room.const_mul_left ((B:ℝ)+1)).bound one_pos
  filter_upwards [hh,hw.large,hJ.nonneg] with t ht hs hp i hi
  rw [Real.norm_of_nonneg hp,one_mul] at ht
  have hn := ((Real.le_norm_self _).trans ht).trans (hS t)
  have ha : B*window w t + 1 ≤ (Actual.Integrability.cap S t:ℝ) := by
    linarith only [hn,hs]
  have hb : 0 ≤ B*window w t := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hs)
  have he := Actual.Integrability.fits S t i (hi.trans (Nat.one_le_cast (α := ℝ) |>.mp
    (by linarith only [ha,hb])))
  have h₀ := (Real.exp_le_exp.mpr ha).trans he
  rw [Real.exp_add] at h₀
  have h₁ : 1 ≤ exp (B*window w t) := Real.one_le_exp hb
  exact Nat.ceil_le.mpr (by nlinarith only [h₀,h₁,Real.add_one_le_exp 1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
