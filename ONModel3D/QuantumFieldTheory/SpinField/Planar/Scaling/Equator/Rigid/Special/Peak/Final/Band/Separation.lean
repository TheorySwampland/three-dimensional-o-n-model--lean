module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Near an active center the microscopic leg is separated
from the origin. Its inverse-distance cost is polynomial in
the aperture and independent of the physical hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero)
open Source.Lattice (Window)
open Source.Insertion (point_bounded point_le drive driveTest)
open Continuity (Bounded Supported)

variable {F : Frame} {w : Window}
    {m E A G B H : ℝ} {p : Chart} {y z : Point 2}

namespace Chart.Price

variable (h : p.Price E)
include h

theorem one : 1 ≤ E :=
  (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.one)).trans h.room

theorem large : p.R ≤ E := by
  have hi : p.R ≤ p.R^2 := by rw [sq]; exact le_mul_of_one_le_right p.large.le p.one
  linarith only [hi,h.room,p.large]

theorem two : 2*p.R^2 ≤ E := by linarith only [h.room,sq_nonneg p.R]

theorem distance {v : Point 2} (hy : p.active v)
    (hd : E*‖v-z‖ ≤ 1) : 1 ≤ E*‖z‖ := by
  have hl : p.R^2 * ‖v-z‖ ≤ 1/2 := by
    linarith only [hd,mul_le_mul_of_nonneg_right h.two (norm_nonneg (v-z))]
  have hv := norm_le_norm_add_norm_sub z v
  rw [norm_sub_rev] at hv
  linarith only [hl,(p.band hy).1,mul_le_mul_of_nonneg_left hv (sq_nonneg p.R),
    mul_le_mul_of_nonneg_right h.two (norm_nonneg z)]

omit h in
theorem mark (hd : 1 ≤ E*‖z‖) (hu : 0 < w.u) :
    z ≠ 0 ∧ Single.shape w.u z ≤ E^3 + E^2 := by
  have hn : z ≠ 0 := fun hz => by norm_num [hz] at hd
  have hz := norm_pos_iff.mpr hn
  have h₁ := (inv_le_iff_one_le_mul₀ hz).mpr hd
  have h₂ := (one_div_le_one_div_of_le hz (le_add_of_nonneg_right hu.le))
  rw [one_div,one_div] at h₂
  refine ⟨hn,?_⟩
  have he (x : ℝ) (hx : 0 < x) (k : ℕ) (hk : x⁻¹ ≤ E) :
      x ^ (-(k:ℝ)) ≤ E^k := by
    rw [rpow_neg hx.le,rpow_natCast,← inv_pow]
    exact pow_le_pow_left₀ (inv_pos.mpr hx).le hk k
  unfold Single.shape
  exact add_le_add (by simpa using he _ (add_pos hz hu) 3 (h₂.trans h₁))
    (by simpa using he _ hz 2 h₁)

theorem local_time (hy : p.domain y) : 0 ≤ p.clock y ∧ exp (p.clock y) ≤ E :=
  ⟨add_nonneg p.shift.1 (log_nonneg (p.height _)),h.duration y hy⟩

theorem at_point (hy : p.domain y) :
    Optics.At E p.s (p.clock y) (p.position y) := by
  have hp := h.one
  have ht := one_le_pow₀ (n := 2) hp
  have he : E ≤ E^3 :=
    by rw [pow_succ]; exact le_mul_of_one_le_left (zero_le_one.trans hp) ht
  exact ⟨⟨hp,p.pos,p.curve.2.trans h.large,p.inverse.trans h.large⟩,(h.local_time hy).1,
    (h.local_time hy).2.trans (he.trans (le_mul_of_one_le_left (le_trans
      (zero_le_one.trans hp) he) (one_le_exp zero_le_one))),h.center.value y hy⟩

omit h in
theorem duration' (h : p.Price (exp m)) (hy : p.domain y) :
    p.clock y ∈ Icc (0:ℝ) (1+3*m) := by
  have hm := one_le_exp_iff.mp h.one
  exact ⟨(h.local_time hy).1,by linarith only [hm,exp_le_exp.mp (h.duration _ hy)]⟩

end Chart.Price

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
