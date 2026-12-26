module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Velocity

/-! Radial velocities away from zero. The relative endpoint angle is measured in the central frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} (G : Graph N V E)

theorem deriv_norm {f : ℝ → ℂ} {v : ℂ} {θ : ℝ}
    (hf : HasDerivAt f (-v) θ) (h : 0 < ‖f θ‖) :
    HasDerivAt (fun φ => ‖f φ‖) (-(v * conj (f θ)).re / ‖f θ‖) θ := by
  have hd := hf.norm_sq.sqrt (sq_pos_of_pos h).ne'
  simp only [sqrt_sq (norm_nonneg _)] at hd
  refine hd.congr_deriv ?_
  change 2 * (-v * conj (f θ)).re / (2 * ‖f θ‖) = _
  rw [neg_mul, Complex.neg_re]
  ring

theorem deriv_log_norm {f : ℝ → ℂ} {v : ℂ} {θ : ℝ}
    (hf : HasDerivAt f (-v) θ) (h : 0 < ‖f θ‖) :
    HasDerivAt (fun φ => log ‖f φ‖) (-cross (f θ) v) θ := by
  refine ((deriv_norm hf h).log h.ne').congr_deriv ?_
  unfold cross
  ring

theorem amp_eq (q : Base N V E) (i : Side E) :
    G.amp q true i = ‖G.A q.1 (corner G.u G.v i) true‖ * ‖q.2 (i.1,true)‖ := by
  simp [Stream.Graph.amp, Stream.Graph.drift]

theorem amp_pos (q : Base N V E) (i : Side E) (ha : 0 < G.amp q true i) :
    0 < ‖G.A q.1 (corner G.u G.v i) true‖ ∧ 0 < ‖q.2 (i.1,true)‖ := by
  rw [amp_eq] at ha
  exact ⟨pos_of_mul_pos_left ha (norm_nonneg _), pos_of_mul_pos_right ha (norm_nonneg _)⟩

theorem deriv_amp (q : Base N V E) (θ : ℝ) (i : Side E)
    (ha : 0 < G.amp (turn G θ q) true i) :
    HasDerivAt (fun φ => G.amp (turn G φ q) true i)
      (-spinRate G (turn G θ q) i * G.amp (turn G θ q) true i) θ := by
  obtain ⟨hA,hC⟩ := amp_pos G _ _ ha
  simp_rw [amp_eq]
  refine ((deriv_norm (deriv_A_true G q θ _) hA).mul
    (deriv_norm (deriv_C_true G q θ _) hC)).congr_deriv ?_
  unfold spinRate cross
  dsimp only
  field_simp
  ring

theorem deriv_log_amp (q : Base N V E) (θ : ℝ) (i : Side E)
    (ha : 0 < G.amp (turn G θ q) true i) :
    HasDerivAt (fun φ => log (G.amp (turn G φ q) true i))
      (-spinRate G (turn G θ q) i) θ :=
  ((deriv_amp G q θ i ha).log ha.ne').congr_deriv (mul_div_cancel_right₀ _ ha.ne')

theorem deriv_T (s : ℝ) (x : Snapshot N V E) (θ : ℝ) (i : Side E)
    (hT : 0 < G.T (turn G θ x.1) s x.2 true i) :
    HasDerivAt (fun φ => G.T (turn G φ x.1) s x.2 true i)
      (-s * leafRate G s (snapshot G θ x) i) θ := by
  refine (deriv_norm (deriv_Z G s x θ i) hT).congr_deriv ?_
  simp only [leafRate, Flow.unit, snapshot, Stream.Graph.T, map_div₀, Complex.conj_ofReal,
    div_mul_eq_mul_div, Complex.div_ofReal_re, mul_assoc]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm (conj _)]
  ring

theorem deriv_log_T (s : ℝ) (x : Snapshot N V E) (θ : ℝ) (i : Side E)
    (hT : 0 < G.T (turn G θ x.1) s x.2 true i) :
    HasDerivAt (fun φ => log (G.T (turn G φ x.1) s x.2 true i))
      (-s * leafRate G s (snapshot G θ x) i / G.T (turn G θ x.1) s x.2 true i) θ :=
  (deriv_T G s x θ i hT).log hT.ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end
