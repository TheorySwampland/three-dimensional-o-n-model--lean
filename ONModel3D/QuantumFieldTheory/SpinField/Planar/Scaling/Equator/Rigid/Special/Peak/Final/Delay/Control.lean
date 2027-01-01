module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Origin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pass two actual lattice bounds to the elementary crossing estimate on the common annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

variable {L c u : ℝ} {z : Point 2}

variable {J W η U : ℝ}

structure Control (F : Frame) (w : Window) (m σ L a η C : ℝ) : Prop where
  cut : Cut m σ L
  amount : 0 ≤ a
  price : 0 ≤ C
  relative : η ∈ Icc (σ*L^2) 1
  base : ∀ z ∈ zone m L, |raw F w 0 0 z| ≤ C*(a*L^4*‖z‖^(-(4:ℝ)))
  change : ∀ z ∈ zone m L, ∀ v ∈ Icc (0:ℝ) (σ*L^2),
    |raw F w v σ z-raw F w 0 0 z| ≤ η*(a*L^4*‖z‖^(-(4:ℝ)))

theorem control (h : Cut m σ L) (ha : 0 ≤ a) (hc : 0 ≤ C) (hh : 0 ≤ H)
    (he : η ∈ Icc (σ*L^2) 1) (hσ : σ ≤ 1) (hz : Origin F w m (C*a))
    (hi : Close F w m σ L a η) (hl : Large F w m σ (H*a)) :
    Control F w m σ L a η (C+1+2*H) := by
  have hp := h.band.pos
  have hn : 0 ≤ η := le_trans (by positivity) he.1
  have hm : 0 ≤ m := by linarith only [h.band.large]
  have hL := one_le_pow₀ (by linarith only [h.large] : 1 ≤ L) (n := 4)
  refine ⟨h,ha,by positivity,he,?_,?_⟩
  · intro z h₁
    obtain ⟨hu,hv⟩ := zone_bounds h h₁
    have hw := le_mul_of_one_le_left (rpow_nonneg (norm_nonneg z) (-(4:ℝ))) hL
    rcases le_total ‖z‖ 1 with hr|hr
    · exact (hz z ⟨hu.1,hr⟩).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith only [hh] : C ≤ C+1+2*H) ha)
        hw (by positivity) (by positivity)).trans_eq (by ring))
    have ht := hi z h₁ 0 ⟨le_rfl,by positivity⟩
    rw [abs_sub_comm] at ht
    have h₂ := hl.base (by positivity) ⟨hp,hσ⟩ hm hr
    have ha' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha he.2)
      (rpow_nonneg (norm_nonneg z) (-(4:ℝ)))
    have h₃ := abs_sub_le (raw F w 0 0 z) (raw F w 0 σ z) 0
    rw [sub_zero,sub_zero] at h₃
    linarith only [h₃,h₂,ht,ha',mul_le_mul_of_nonneg_left hw ha,
      mul_le_mul_of_nonneg_left hv (mul_nonneg hh ha),
      show 0 ≤ C*(a*L^4*‖z‖^(-(4:ℝ))) by positivity]
  intro z h₁ v hv
  exact (hi z h₁ v hv).trans ((mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (rpow_nonneg (norm_nonneg z) (-(4:ℝ))) hL)
    (mul_nonneg ha hn)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
