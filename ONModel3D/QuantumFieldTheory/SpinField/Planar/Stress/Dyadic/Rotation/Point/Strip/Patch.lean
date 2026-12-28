module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Contour

/-!
# Patching analytic angular charts on a cylinder

On each consecutive rectangle compare the chosen periodic values to
one analytic chart. Interior edges cancel exactly in the sum, so the
number of rectangles enters only as a linear factor in the error.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open MeasureTheory
open Complex (I)

/-- Local holomorphic models for a common selection of angular values. -/
structure Charts (F : ℂ → ℂ) (H w ε : ℝ) : Prop extends Readable F where
  periodic : ∀ b, Function.Periodic (row F b) period
  near : ∀ x : ℝ, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    ∀ t : ℝ, |t-x| ≤ w → ∀ b : ℝ, |b| ≤ 2*H → ‖F (coord t b) - G (coord t b)‖ ≤ ε

variable {F G : ℂ → ℂ} {x y a b H w ε : ℝ} {m : ℕ}

theorem abs_between {u v t : ℝ} (hu : |u| ≤ H) (hv : |v| ≤ H)
    (ht : t ∈ uIcc u v) : |t| ≤ H := by
  rw [uIcc, mem_Icc] at ht
  exact abs_le.mpr ⟨(le_min (abs_le.mp hu).1 (abs_le.mp hv).1).trans ht.1,
    ht.2.trans (max_le (abs_le.mp hu).2 (abs_le.mp hv).2)⟩

private theorem across {x y t : ℝ} (h : |y-x| ≤ w) (ht : t ∈ uIcc x y) :
    |t-x| ≤ w := by
  have hw := (abs_nonneg _).trans h
  rw [uIcc, mem_Icc] at ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hl : x-w ≤ min x y := le_min (by linarith only [hw]) (by linarith only [h₁])
  have hu : max x y ≤ x+w := max_le (by linarith only [hw]) (by linarith only [h₂])
  exact abs_le.mpr ⟨by linarith only [hl, ht.1], by linarith only [hu, ht.2]⟩

theorem Charts.contour_piece (hc : Charts F H w ε) (hε : 0 ≤ ε)
    (ha : |a| ≤ 2*H) (hb : |b| ≤ 2*H) (hw : |y-x| ≤ w)
    (hg : Differentiable ℂ G) (hm : ∀ t : ℝ, ∀ s ∈ uIcc a b, ‖G (coord t s)‖ ≤ 1) :
    ‖contour (F*G) x y a b‖ ≤ 2 * (ε*w) + 2 * (ε*(4*H)) := by
  obtain ⟨g, hgd, hge⟩ := hc.near x
  have he (t) (ht : t ∈ uIcc x y) (s) (hs : s ∈ uIcc a b) :
      ‖(F*G) (coord t s) - (g*G) (coord t s)‖ ≤ ε := by
    rw [Pi.mul_apply, Pi.mul_apply, ← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hm t s hs)).trans
      (hge t (across hw ht) s (abs_between ha hb hs))
  have hv : |b-a| ≤ 4*H := (abs_sub _ _).trans (by linarith only [ha,hb])
  refine (contour_le (hc.toReadable.mul hg.continuous) (hgd.mul hg) he).trans ?_
  gcongr

theorem Charts.period_bound (hc : Charts F H w ε) (hε : 0 ≤ ε)
    (ha : |a| ≤ 2*H) (hb : |b| ≤ 2*H) (hm : 0 < m) (hw : period ≤ m * w)
    (hg : Differentiable ℂ G) (hd : ∀ t : ℝ, ∀ s ∈ uIcc a b, ‖G (coord t s)‖ ≤ 1) :
    ‖contour (F*G) 0 period a b‖ ≤ (m : ℝ) * (2 * (ε*w) + 2 * (ε*(4*H))) := by
  let step := period / m
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs : 0 ≤ step := (div_pos period_pos hp).le
  have hs' : step ≤ w := (div_le_iff₀' hp).mpr hw
  let U := 2 * (ε*w) + 2 * (ε*(4*H))
  have h (i : ℕ) : ‖contour (F*G) 0 (i*step) a b‖ ≤ (i : ℝ) * U := by
    induction i with
    | zero => simp [contour]
    | succ i ih =>
      rw [Nat.cast_succ, add_mul _ 1 step, one_mul, ← contour_add
        (hc.toReadable.mul hg.continuous) 0 (i*step), add_mul, one_mul]
      refine (norm_add_le _ _).trans (add_le_add ih ?_)
      exact hc.contour_piece hε ha hb (by rw [add_sub_cancel_left, abs_of_nonneg hs]; exact hs')
        hg hd
  simpa only [step, U, mul_div_cancel₀ _ hp.ne'] using h m

theorem Readable.integrable (hf : Readable F) (b : ℝ) : Integrable (row F b) angles :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le period_pos.le).mp
    (hf.across b 0 period)).smul_measure (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_ne_zero_iff.mpr period_pos))

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
