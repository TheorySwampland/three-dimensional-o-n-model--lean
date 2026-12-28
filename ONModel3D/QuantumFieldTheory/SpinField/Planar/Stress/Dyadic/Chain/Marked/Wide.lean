module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Varied

/-!
# Physical positions in a table with different sensor templates

Position derivatives use physical coordinates. The ratio of the
macroscopic length to the sensor length can grow with the mesh size.
An individual rotation preserves the Euclidean radius and a translation
of parameter at most one increases it by at most two.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Marked

open Critical NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology

open Critical.Interaction hiding radius
open Variation
open Response.Root (dilate)

structure Room (P : Plan) (R N : ℝ) (L : ℕ) : Prop where
  schedule : Report.Schedule P.law P.window P.k R N L
  regular : ModestAt P.window P.k L
  origin : P.origin = 0
  lower : R ≤ P.spacing
  upper : P.spacing ≤ R * Real.exp L
  cutoff : P.spacing * Real.exp L ≤ P.cutoff

structure Fits (C : Channel) (R : ℝ) (L j : ℕ) : Prop where
  lower : R ≤ C.length
  upper : C.length ≤ 64 * R
  height : C.height ≤ 2
  position : radius C.pos ≤ Real.exp L / 32 + 2 * (j : ℝ)

variable {P : Plan} {C : Channel} {R N : ℝ} {L j m : ℕ}

theorem Fits.mono (h : Fits C R L j) (hj : j ≤ m) : Fits C R L m :=
  {h with position := h.position.trans (by gcongr)}

theorem Fits.shift (h : Fits C R L j) (a : Label) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Fits (C.shift a t) R L (j + 1) := by
  refine ⟨h.lower, h.upper, h.height, ?_⟩
  have hs : ‖(1 * t) • (probe a).1‖ ≤ 1 := by
    rw [norm_smul, one_mul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (probe_bound a).1
  have he (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  have hadd (x y : Point 2) : radius (x + y) ≤ radius x + radius y := by
    rw [he, he, he]
    exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  change radius (pose 1 a t C.pos) ≤ _
  refine (hadd _ _).trans ?_
  rw [Grid.turn_radius, Nat.cast_add, Nat.cast_one]
  refine (add_le_add h.position ((Scaling.Collision.Ring.radius_le_two_norm _).trans
    (mul_le_mul_of_nonneg_left hs zero_le_two))).trans_eq ?_
  ring

namespace Room
variable (h : Room P R N L)

include h

theorem space : 8 ≤ R := h.schedule.control.length_ge h.schedule.radius

theorem length (hc : Fits C R L j) : 4 ≤ C.length := by linarith only [hc.lower, h.space]

theorem length_pos (hc : Fits C R L j) : 0 < C.length := by linarith only [h.length hc]

theorem spacing_pos : 0 < P.spacing := h.schedule.control.pos.trans_le h.lower

theorem growth : 65 ≤ Real.exp (L : ℝ) :=
  le_trans (by linarith only [h.schedule.size]) (Real.add_one_le_exp _)

theorem extent (hc : Fits C R L j) (hj : j ≤ 3) : ‖C.pos‖ ≤ Real.exp L / 8 := by
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  refine (Scaling.Collision.norm_le_radius _).trans (hc.position.trans ?_)
  linarith only [h.growth, hj']

theorem center_bound (hc : Fits C R L j) (hj : j ≤ 3) :
    ‖P.center C‖ ≤ P.spacing * (Real.exp L / 8) := by
  rw [Plan.center, h.origin, zero_add, norm_smul, Real.norm_of_nonneg h.spacing_pos.le]
  exact mul_le_mul_of_nonneg_left (h.extent hc hj) h.spacing_pos.le

theorem fits_box (hc : Fits C R L j) (hj : j ≤ 3) :
    ‖P.center C‖ + C.length / 2 < P.cutoff := by
  have hp := h.spacing_pos
  linarith only [h.center_bound hc hj, h.cutoff, hc.upper, hp, h.lower,
    mul_le_mul_of_nonneg_left h.growth hp.le]

theorem wide (hc : Fits C R L j) (hj : j ≤ 3) :
    (P.sensor C).Wide R N := by
  refine ⟨hc.lower.trans (show C.length ≤ 2 * C.length by linarith only [h.length hc]), hc.upper, hc.height,
    (h.center_bound hc hj).trans ?_⟩

  have ht : 2 * (Real.exp L * Real.exp L) ≤ Real.exp N := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [h.growth] : 2 ≤ Real.exp L)
      (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [Report.power_step h.schedule.size (show 1 < 18 by decide),
      h.schedule.degree, h.schedule.size]
  have hr := h.schedule.control.pos
  linarith only [mul_le_mul_of_nonneg_right h.upper (Real.exp_pos (L : ℝ)).le,
    mul_le_mul_of_nonneg_left ht hr.le, mul_pos hr (Real.exp_pos N)]

theorem exact_signal (hc : Fits C R L j) (hj : j ≤ 3) :
    (P.sensor C).signal P.window P.law P.k = P.signal C := by
  apply Mesh.Rotation.Sensor.signal_eq
  intro v hv
  rw [mem_box_norm, ← Grid.norm_embed]
  have hw : ‖Grid.embed v - P.center C‖ ≤ C.length / 2 :=
    P.window.weight_support h.schedule.kmin (h.length hc) hv
  exact (norm_le_norm_sub_add _ (P.center C)).trans ((add_le_add hw le_rfl).trans
    ((add_comm _ _).trans_le (h.fits_box hc hj).le))

theorem ratio (hc : Fits C R L j) : |P.ratio C| ≤ Real.exp L := by
  rw [Plan.ratio, abs_of_pos (div_pos h.spacing_pos (h.length_pos hc)), div_le_iff₀ (h.length_pos hc),
    mul_comm]
  exact h.upper.trans (mul_le_mul_of_nonneg_right hc.lower (Real.exp_pos _).le)

theorem speed (hc : Fits C R L j) (hj : j ≤ 3) (a : Label) :
    SpeedBound (P.ratio C • C.pos) (dilate (P.ratio C) (probe a)) (Real.exp (2 * L)) := by
  have hr := h.ratio hc
  have ht := mul_le_mul_of_nonneg_right h.growth (Real.exp_pos (L : ℝ)).le
  rw [two_mul, Real.exp_add]
  refine ⟨?_, (probe_bound a).2.trans (by linarith only [h.growth, ht])⟩
  have hs : ‖P.ratio C • (probe a).1‖ ≤ Real.exp L := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (probe_bound a).1).trans hr
  have hp : ‖P.ratio C • C.pos‖ ≤ Real.exp L * (Real.exp L / 8) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hr (h.extent hc hj) (norm_nonneg _) (Real.exp_pos _).le
  refine (norm_add_le _ _).trans ((add_le_add hs ((cross_bound _ _).trans
    (mul_le_of_le_one_right (by positivity) (probe_bound a).2))).trans ?_)
  linarith only [hp, ht, h.growth]

theorem signal_modest (hc : Fits C R L j) : Flow.Modest P.law L (P.signal C) :=
  h.regular.sensor (r := P.cutoff) h.schedule.control.free (h.length hc) hc.height (Or.inl rfl)
    C.frame (P.center C) C.color none

theorem first_modest (hc : Fits C R L j) (hj : j ≤ 3) (a : Label) :
    Flow.Modest P.law L (P.first C a) :=
  h.regular.first (r := P.cutoff) h.schedule.control.free (h.length hc) hc.height (Or.inl rfl)
    C.frame (P.center C) C.color (h.speed hc hj a)

theorem second_modest (hc : Fits C R L j) (hj : j ≤ 3) (a b : Label) :
    Flow.Modest P.law L (P.second C a b) :=
  h.regular.second (r := P.cutoff) h.schedule.control.free (h.length hc) hc.height (Or.inl rfl)
    C.frame (P.center C) C.color (h.speed hc hj a) (h.speed hc hj b)

theorem third_modest (hc : Fits C R L j) (hj : j ≤ 3) (a b : Label) :
    Flow.Modest P.law L (P.third C a b) :=
  h.regular.third (r := P.cutoff) h.schedule.control.free (h.length hc) hc.height (Or.inl rfl)
    C.frame (P.center C) C.color (h.speed hc hj a) (h.speed hc hj b) (h.speed hc hj b)

theorem signal_moderate (hc : Fits C R L j) (hj : j ≤ 2) (b : Label)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Flow.Moderate (P.signalPath C b) L t := by
  have he := hc.shift b ht
  have hl := h.length_pos hc
  refine ⟨?_, ?_, ?_⟩
  · rw [Plan.signalPath_val P hl]
    exact h.signal_modest he
  · rw [Plan.signalPath_vel P hl]
    exact h.first_modest he (by omega) _
  rw [Plan.signalPath_acc P hl]
  exact h.second_modest he (by omega) _ _

theorem first_moderate (hc : Fits C R L j) (hj : j ≤ 2) (a b : Label)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Flow.Moderate (P.firstPath C a b) L t := by
  have he := hc.shift b ht
  have hl := h.length_pos hc
  refine ⟨?_, ?_, ?_⟩
  · rw [Plan.firstPath_val P hl]
    exact h.first_modest he (by omega) _
  · rw [Plan.firstPath_vel P hl]
    exact h.second_modest he (by omega) _ _
  rw [Plan.firstPath_acc P hl]
  exact h.third_modest he (by omega) _ _


end Room

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
