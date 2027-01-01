module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Constants
import Mathlib.Tactic.Positivity

/-! Bounds for a translated source and its variation.
The height bound is independent of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Equator.Quiet.Profile (gain gain_pos codim)
open Source.Lattice (Window Units chartDecay chartDecay_pos scalePrice)
open Source.Motion (D D_pos Q Q_nonneg)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Optics

variable {F : Frame} {w : Window} {m t t' s E B C R : ℝ} {c d x y : Point 2}

def amplitude (B E : ℝ) := B^2 * cost E^3

def variation (B E : ℝ) := B * amplitude B E * (2*E) + B * amplitude B E

theorem amplitude_ge (hb : 1 ≤ B) (he : 1 ≤ E) : 1 ≤ amplitude B E :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_pow₀ (cost_one he))

theorem variation_ge (hb : 1 ≤ B) (he : 1 ≤ E) : amplitude B E ≤ variation B E := by
  have ha := zero_le_one.trans (amplitude_ge hb he)
  have hh := zero_le_one.trans he
  have hp := zero_le_one.trans hb
  exact (le_mul_of_one_le_left ha hb).trans (le_add_of_nonneg_left (by positivity))

theorem At.length_continuous (h : At E s t c) : Continuous (Single.length t s c) :=
  LipschitzWith.continuous (K := ⟨2*E,mul_nonneg zero_le_two (zero_le_one.trans h.one)⟩)
    (LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq,dist_eq_norm]
      exact h.length_spatial x y)

def source (F : Frame) (w : Window) (t s : ℝ) (c d : Point 2) :=
  F.source (Single.window w d) (Single.length t s c)

theorem field_compact (F : Frame) (hw : 0 < w.f) (t s : ℝ) (c d : Point 2) :
    HasCompactSupport (source F w t s c d) :=
  ((cut_compact hw).comp_homeomorph (Homeomorph.addRight d)).mul_right

theorem At.field_continuous (h : At E s t c) (hν : IsFreeBoundaryState betaChi F.ν)
    (w : Window) (d : Point 2) : Continuous (source F w t s c d) := by
  have hc : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun r => (Source.Insertion.gain_hasDerivAt_exp hν _ r).continuousAt
  exact ((cut_smooth w.f).continuous.comp (continuous_id.add continuous_const)).mul
    (hc.comp h.length_continuous)

theorem field_bound (F : Frame) (w : Window) (t s : ℝ) (c d y : Point 2) :
    source F w t s c d y ∈ Icc (0:ℝ) (gain F.ν F.t (exp (Single.length t s c y))) :=
  ⟨mul_nonneg (cut_mem _ _).1 (gain_pos (exp_pos _)).le,
    mul_le_of_le_one_left (gain_pos (exp_pos _)).le (cut_mem _ _).2⟩

theorem At.positive (h : At E s t c) (hb : Constants F.ν B) (hw : 0 < w.f) (d : Point 2) :
    PositiveSource (source F w t s c d) (B^2) := by
  have hk := field_compact F hw t s c d
  refine ⟨⟨(h.field_continuous hb.free w d).integrable_of_hasCompactSupport hk,hk⟩,fun y => ?_⟩
  have he : (1+‖(0:Point 2)‖)^2 ≤ 1 * exp (Single.length t s c y) := by
    simpa using one_le_exp (h.length_nonneg y)
  exact ⟨(field_bound F w t s c d y).1,(field_bound F w t s c d y).2.trans
    (by simpa using hb.price.gain_le le_rfl he F.t)⟩

theorem At.decay (h : At E s t c) (hb : Constants F.ν B) (w : Window) (d y : Point 2) :
    |source F w t s c d y| ≤ amplitude B E * chartDecay y := by
  rw [abs_of_nonneg (field_bound F w t s c d y).1]
  exact (field_bound F w t s c d y).2.trans (hb.price.gain_le (cost_one h.one) (h.radius y) F.t)

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
