module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Reading

/-!
# The finite region traversed by the sensors

There are at most three motions with parameter in the unit interval.
A rotation preserves the Euclidean radius. A translation enlarges it
by at most two in the sup norm comparison.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation


open Critical NonGaussian Scaling.Collision
open Critical.Interaction hiding radius
open Response.Root (dilate)

namespace Plan

structure Ready (P : Plan) (N M : ℝ) (L : ℕ) : Prop where
  schedule : Report.Schedule P.law P.window P.k P.spacing N L
  regular : ModestAt P.window P.k L
  depth : 1 ≤ M
  upper : M ≤ Real.exp (L : ℝ)
  origin : ‖P.origin‖ ≤ 1
  cutoff : 600 * (P.spacing * M) ≤ P.cutoff

structure Fits (P : Plan) (C : Channel) (M : ℝ) (j : ℕ) : Prop where
  lower : P.spacing ≤ 2 * C.length
  upper : C.length ≤ 2 * P.spacing
  height : C.height ≤ 2
  location : radius C.pos ≤ 500 * M + 2 * (j : ℝ)

variable {P : Plan} {C : Channel} {N M : ℝ} {L j m : ℕ}

theorem Fits.mono (h : P.Fits C M j) (hj : j ≤ m) : P.Fits C M m :=
  {h with location := h.location.trans (by gcongr)}

private theorem euclidean_triangle (x y : Point 2) : radius (x + y) ≤ radius x + radius y := by
  have he (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  rw [he, he, he]
  exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem Fits.shift (h : P.Fits C M j) (a : Label) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : P.Fits (C.shift a t) M (j + 1) := by
  refine ⟨h.lower, h.upper, h.height, ?_⟩
  have hs : ‖(1 * t) • (probe a).1‖ ≤ 1 := by
    rw [norm_smul, one_mul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (probe_bound a).1
  change radius (pose 1 a t C.pos) ≤ _
  refine (euclidean_triangle _ _).trans ?_
  rw [Grid.turn_radius, Nat.cast_add, Nat.cast_one]
  refine (add_le_add h.location ((Scaling.Collision.Ring.radius_le_two_norm _).trans
    (mul_le_mul_of_nonneg_left hs zero_le_two))).trans_eq ?_
  ring

namespace Ready

variable (h : P.Ready N M L)

include h

theorem length : 8 ≤ P.spacing := h.schedule.control.length_ge h.schedule.radius

theorem sensor_length (hc : P.Fits C M j) : 4 ≤ C.length := by
  linarith only [hc.lower, h.length]

theorem sensor_pos (hc : P.Fits C M j) : 0 < C.length := by
  linarith only [h.sensor_length hc]

theorem distance (hc : P.Fits C M j) (hj : j ≤ 3) : ‖C.pos‖ ≤ 506 * M := by
  have hm : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  refine (norm_le_radius C.pos).trans (hc.location.trans ?_)
  linarith only [hm, h.depth]

theorem center_bound (hc : P.Fits C M j) (hj : j ≤ 3) :
    ‖P.center C‖ ≤ 507 * (P.spacing * M) := by
  have hp := h.schedule.control.pos
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hp.le]
  linarith only [h.origin, mul_le_mul_of_nonneg_left (h.distance hc hj) hp.le,
    mul_le_mul_of_nonneg_left h.depth hp.le, h.length]

theorem growth : 10000 ≤ Real.exp (L : ℝ) := by
  have h₁ := Real.pow_div_factorial_le_exp (L : ℝ) (Nat.cast_nonneg _) 3
  norm_num [Nat.factorial] at h₁
  linarith only [h₁, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) h.schedule.size 3]

theorem span : 10000 * M ≤ Real.exp N := by
  refine (mul_le_mul h.growth h.upper (zero_le_one.trans h.depth)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [Report.power_step h.schedule.size (show 1 < 18 by decide), h.schedule.degree,
    h.schedule.size]

theorem valid (hc : P.Fits C M j) (hj : j ≤ 3) : (P.sensor C).Valid P.spacing N := by
  refine ⟨hc.lower, hc.upper, hc.height, (h.center_bound hc hj).trans ?_⟩
  have hp := h.schedule.control.pos
  linarith only [mul_le_mul_of_nonneg_left h.span hp.le, mul_pos hp (zero_lt_one.trans_le h.depth)]

theorem fits_box (hc : P.Fits C M j) (hj : j ≤ 3) :
    ‖P.center C‖ + C.length / 2 ≤ P.cutoff := by
  have hp := h.schedule.control.pos
  linarith only [h.center_bound hc hj, h.cutoff, hc.upper, hp,
    mul_le_mul_of_nonneg_left h.depth hp.le]

theorem exact_signal (hc : P.Fits C M j) (hj : j ≤ 3) :
    (P.sensor C).signal P.window P.law P.k = P.signal C := by
  apply Rotation.Sensor.signal_eq
  intro v hv
  rw [mem_box_norm, ← Grid.norm_embed]
  have hw : ‖Grid.embed v - P.center C‖ ≤ C.length / 2 :=
    P.window.weight_support h.schedule.kmin (h.sensor_length hc) hv
  exact (norm_le_norm_sub_add _ (P.center C)).trans ((add_le_add hw le_rfl).trans
    ((add_comm _ _).trans_le (h.fits_box hc hj)))

theorem speed (hc : P.Fits C M j) (hj : j ≤ 3) (a : Label) :
    SpeedBound (P.ratio C • C.pos) (dilate (P.ratio C) (probe a)) (Real.exp (2 * L)) := by
  have hr : |P.ratio C| ≤ 2 := by
    have hp := h.sensor_pos hc
    rw [ratio, abs_of_pos (div_pos h.schedule.control.pos hp), div_le_iff₀ hp]
    exact hc.lower
  have he : 2048 * M ≤ Real.exp (2 * L) := by
    rw [two_mul, Real.exp_add]
    exact mul_le_mul (by linarith only [h.growth]) h.upper (zero_le_one.trans h.depth)
      (Real.exp_pos _).le

  refine ⟨?_, (probe_bound a).2.trans (by linarith only [he, h.depth])⟩
  have hs : ‖P.ratio C • (probe a).1‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (probe_bound a).1).trans hr
  have hp : ‖P.ratio C • C.pos‖ ≤ 2 * (506 * M) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hr (h.distance hc hj) (norm_nonneg _) zero_le_two
  refine (norm_add_le _ _).trans ((add_le_add hs ((cross_bound _ _).trans
    (mul_le_of_le_one_right (by positivity) (probe_bound a).2))).trans ?_)
  linarith only [hp, he, h.depth]

theorem signal_modest (hc : P.Fits C M j) : Flow.Modest P.law L (P.signal C) :=
  h.regular.sensor (r := P.cutoff) h.schedule.control.free (h.sensor_length hc) hc.height (Or.inl rfl)
    C.frame (P.center C) C.color none

theorem first_modest (hc : P.Fits C M j) (hj : j ≤ 3) (a : Label) :
    Flow.Modest P.law L (P.first C a) :=
  h.regular.first (r := P.cutoff) h.schedule.control.free (h.sensor_length hc) hc.height (Or.inl rfl)
    C.frame (P.center C) C.color (h.speed hc hj a)

theorem second_modest (hc : P.Fits C M j) (hj : j ≤ 3) (a b : Label) :
    Flow.Modest P.law L (P.second C a b) :=
  h.regular.second (r := P.cutoff) h.schedule.control.free (h.sensor_length hc) hc.height (Or.inl rfl)
    C.frame (P.center C) C.color (h.speed hc hj a) (h.speed hc hj b)

theorem third_modest (hc : P.Fits C M j) (hj : j ≤ 3) (a b : Label) :
    Flow.Modest P.law L (P.third C a b) :=
  h.regular.third (r := P.cutoff) h.schedule.control.free (h.sensor_length hc) hc.height (Or.inl rfl)
    C.frame (P.center C) C.color (h.speed hc hj a) (h.speed hc hj b) (h.speed hc hj b)

theorem signal_moderate (hc : P.Fits C M j) (hj : j ≤ 2) (b : Label)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Flow.Moderate (P.signalPath C b) L t := by
  have he := hc.shift b ht
  have hl := h.sensor_pos hc
  refine ⟨?_, ?_, ?_⟩
  · rw [signalPath_val P hl]
    exact h.signal_modest he
  · rw [signalPath_vel P hl]
    exact h.first_modest he (by omega) _
  rw [signalPath_acc P hl]
  exact h.second_modest he (by omega) _ _

theorem first_moderate (hc : P.Fits C M j) (hj : j ≤ 2) (a b : Label)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Flow.Moderate (P.firstPath C a b) L t := by
  have he := hc.shift b ht
  have hl := h.sensor_pos hc
  refine ⟨?_, ?_, ?_⟩
  · rw [firstPath_val P hl]
    exact h.first_modest he (by omega) _
  · rw [firstPath_vel P hl]
    exact h.second_modest he (by omega) _ _
  rw [firstPath_acc P hl]
  exact h.third_modest he (by omega) _ _

theorem comparison {I : Type} [Fintype I] {S : I → Channel}
    (hs : ∀ i, P.Fits (S i) M 2) (hm : (Fintype.card I : ℝ) ≤ L)
    (a : Label) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Report.Comparison P.law (fun i => (P.signalPath (S i) a).val t)
      (fun i => (P.signalPath (S i) a).val 0) L := by
  have he := h.schedule.moved hm (fun i => h.valid (hs i) (by decide)) (spin a t) (P.shift a t)
  have h₁ (i) : (P.signalPath (S i) a).val t =
      ((P.sensor (S i)).move (spin a t) (P.shift a t)).signal P.window P.law P.k := by
    rw [← P.sensor_shift, P.signalPath_val (h.sensor_pos (hs i)),
      h.exact_signal ((hs i).shift a ht) (by decide)]
  have h₂ (i) : (P.signalPath (S i) a).val 0 =
      (P.sensor (S i)).signal P.window P.law P.k := by
    rw [P.signalPath_val (h.sensor_pos (hs i)), Channel.shift_zero,
      h.exact_signal (hs i) (by decide)]
  simp only [h₁, h₂]
  exact he

end Ready

end Plan

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
