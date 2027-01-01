module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Mark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A homogeneous size for arbitrary directions before polarization.
Spatial regularity is needed only for the source coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}


structure Grade (w : Window) (c : Point 2) (d : State w) (P : ℝ) : Prop where
  positive : 0 ≤ P
  bound : ∀ y, |input w d y| ≤ P * decay (y-c)
  local_bound : ∀ y z, dist z y ≤ 1 →
    |input w d z - input w d y| ≤ P * decay (y-c) * dist z y^(1/8:ℝ)
  counter : ∀ y : Disc w, |d.2 y| ≤ P * depth y.val^(1/16:ℝ)

namespace Grade

theorem zero (w : Window) (c : Point 2) : Grade w c 0 0 := by
  constructor <;> simp [input]

theorem add (h : Grade w c b A) (k : Grade w c d K) : Grade w c (b+d) (A+K) := by
  have ha (y) : input w (b+d) y = input w b y + input w d y := by
    change cut w.f y * (b.1 (pin w y) + d.1 (pin w y)) = _
    exact mul_add ..
  refine ⟨add_nonneg h.positive k.positive,fun y => ?_,fun y z hz => ?_,fun y => ?_⟩
  · rw [ha,add_mul]
    exact (abs_add_le ..).trans (add_le_add (h.bound y) (k.bound y))
  · rw [ha,ha,add_sub_add_comm,add_mul,add_mul]
    exact (abs_add_le ..).trans (add_le_add (h.local_bound y z hz) (k.local_bound y z hz))
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (h.counter y) (k.counter y))

theorem smul (h : Grade w c d A) (r : ℝ) : Grade w c (r • d) (|r| * A) := by
  have he (y) : input w (r • d) y = r*input w d y := by
    change cut w.f y * (r * d.1 (pin w y)) = _
    exact mul_left_comm _ _ _
  refine ⟨mul_nonneg (abs_nonneg _) h.positive,fun y => ?_,fun y z hz => ?_,fun y => ?_⟩
  · rw [he,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound y) (abs_nonneg _)
  · rw [he,he,← mul_sub,abs_mul,mul_assoc |r| A,mul_assoc |r|]
    exact mul_le_mul_of_nonneg_left (h.local_bound y z hz) (abs_nonneg _)
  change |r*d.2 y| ≤ _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.counter y) (abs_nonneg _)

theorem mono (h : Grade w c d A) (ha : A ≤ K) : Grade w c d K := by
  refine ⟨h.positive.trans ha,fun y => (h.bound y).trans
    (mul_le_mul_of_nonneg_right ha (decay_pos _).le),fun y z hz => ?_,fun y => ?_⟩
  · exact (h.local_bound y z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (decay_pos _).le) (rpow_nonneg dist_nonneg _))
  exact (h.counter y).trans (mul_le_mul_of_nonneg_right ha (rpow_nonneg (depth_pos _).le _))

end Grade
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
