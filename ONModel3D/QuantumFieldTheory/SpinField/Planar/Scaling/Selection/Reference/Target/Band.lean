module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exterior tests determine the low projection when the remainder
decays more rapidly than the inverse growth of the retained sector.
The separating estimates need not have uniform constants across cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target

open Filter

variable {𝕜 V E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The inverse growth bound is only on representatives. The direct
decay bound is only on the kernel. -/
structure Band (Q : V →L[𝕜] E) (S : E →L[𝕜] V) (R : ℕ → V →L[𝕜] H) (r l : ℝ) : Prop where
  project : ∀ v, Q (S v) = v
  remainder : 0 ≤ r
  growth : 0 ≤ l
  gap : r*l < 1
  high : ∀ x, Q x = 0 → ∃ B ≥ 0, ∀ᶠ n in atTop, ‖R n x‖ ≤ B * r^n
  low : ∀ v, ∃ A ≥ 0, ∀ᶠ n in atTop, ‖v‖ ≤ A * l^n * ‖R n (S v)‖

variable {Q : V →L[𝕜] E} {S : E →L[𝕜] V} {R : ℕ → V →L[𝕜] H} {r l : ℝ}

/-- A sufficient condition phrased in terms of the finite-dimensional
transfer and a fixed set of exterior tests. It permits non-diagonal
transfer matrices. -/
theorem of_transfer (hp : ∀ v, Q (S v) = v) (hr : 0 ≤ r) (hl : 0 ≤ l) (hg : r*l < 1)
    (L : E →L[𝕜] E) (O : E →L[𝕜] H) {C : ℝ} (hc : 0 ≤ C)
    (ho : ∀ v, ‖v‖ ≤ C * ‖O v‖)
    (ht : ∀ n v, R n (S v) = O ((L^n) v))
    (hi : ∀ n v, ‖v‖ ≤ C * l^n * ‖(L^n) v‖)
    (hh : ∀ n x, Q x = 0 → ‖R n x‖ ≤ C * r^n * ‖x‖) : Band Q S R r l := by
  refine ⟨hp,hr,hl,hg,fun x hx => ⟨C*‖x‖,by positivity, .of_forall fun n => ?_⟩,
    fun v => ⟨C^2,sq_nonneg _, .of_forall fun n => ?_⟩⟩
  · exact (hh n x hx).trans_eq (by ring)
  · rw [ht]
    refine (hi n v).trans ((mul_le_mul_of_nonneg_left (ho _) (by positivity)).trans ?_)
    exact le_of_eq (by ring)

namespace Band

variable (h : Band Q S R r l)
include h

theorem determine {x y : V} (he : ∀ᶠ n in atTop, R n x = R n y) : Q x = Q y := by
  let v := Q (x-y)
  let z := x-y-S v
  have hz : Q z = 0 := by rw [show z = x-y-S v from rfl, map_sub, h.project]; exact sub_self _
  obtain ⟨B,hb,hh⟩ := h.high z hz
  obtain ⟨A,ha,hl⟩ := h.low v
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg h.remainder h.growth) h.gap).const_mul (A*B)
  rw [mul_zero] at ht
  have hn : ‖v‖ ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [he,hh,hl] with n hu hw hy
    have hm : R n z = -(R n (S v)) := by simp only [z, map_sub, hu, sub_self, zero_sub]
    rw [hm, norm_neg] at hw
    refine hy.trans ((mul_le_mul_of_nonneg_left hw (mul_nonneg ha (pow_nonneg h.growth _))).trans ?_)
    rw [mul_pow]
    exact le_of_eq (by ring)
  have hv : Q (x-y) = 0 := norm_le_zero_iff.mp hn
  rwa [map_sub, sub_eq_zero] at hv

theorem low_bound {x y : V} {A B : ℝ} (he : ∀ᶠ n in atTop, R n x = R n y)
    (ha : ‖Q‖ ≤ A) (hb : ‖y‖ ≤ B) : ‖Q x‖ ≤ A * B := by
  rw [h.determine he]
  exact (Q.le_opNorm _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg Q).trans ha))

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target
