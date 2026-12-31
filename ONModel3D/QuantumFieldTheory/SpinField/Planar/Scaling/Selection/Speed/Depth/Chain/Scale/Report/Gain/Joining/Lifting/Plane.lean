module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare a power of a cylinder with the lift of its propagated
low part. The sum of the errors still decays at the original rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

section

def loss (d C : ℝ) := C + seriesCost (d/2) (charge d C)*C

theorem loss_pos (hd : 0 < d) (hC : 0 < C) : 0 < loss d C :=
  add_pos_of_pos_of_nonneg hC (mul_nonneg
    (seriesCost_nonneg (half_pos hd) (charge_nonneg _ hC.le)) hC.le)

omit [NormedSpace ℝ F] in
theorem combine (hd : 0 < d) (hC : 0 ≤ C)
    (hz : ‖z‖ ≤ C*(1+(r:ℝ))^a*D) (t : ℕ) :
    C*(1+(r:ℝ))^a*exp (-(d*t))*D + seriesCost (d/2) (charge d C)*exp (-(d*t))*‖z‖ ≤
      loss d C*(1+(r:ℝ))^a*exp (-(d*t))*D := by
  have hp := seriesCost_nonneg (half_pos hd) (charge_nonneg d hC)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz
    (by positivity : 0 ≤ seriesCost (d/2) (charge d C)*exp (-(d*t))))).trans_eq ?_
  unfold loss
  ring

theorem loosen (hd : 0 < d) (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : c ≤ d) (hR : loss d C ≤ R)
    (t r a : ℕ) :
    loss d C*(1+(r:ℝ))^a*exp (-(d*t))*D ≤ R*(1+(r:ℝ))^a*exp (-(c*t))*D := by
  have hp := seriesCost_nonneg (half_pos hd) (charge_nonneg d hC)
  have hr := (show 0 ≤ loss d C from add_nonneg hC (mul_nonneg hp hC)).trans hR
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hR (by positivity))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg t))))
      (Real.exp_pos _).le (by positivity)) hD

namespace Frame

variable {f : Frame x F}

/-- Correct each cylinder once by a fixed local column. Its residual
is estimated before applying the inverse dynamics. -/
def High (f : Frame x F) (k a : ℕ) (d C : ℝ) : Prop :=
  ∀ (r : ℕ) (V : Hilbert p), Admitted x V → FixedOn x.strict r V →
    ∀ D : ℝ, NormLE p (4*k) D V →
    ∃ z, ‖z‖ ≤ C*(1+(r:ℝ))^a*D ∧
      ∀ t : ℕ, NormLE p k (C*(1+(r:ℝ))^a*exp (-(d*t))*D) ((x.step^t) (V-f.seed z))

theorem Lift.damping (u : f.Lift j α P) (hi : f.Inverse d C) (hh : f.Decay k d C)
    (h : f.High k a d C) (hk : 2 ≤ k) (hd : 0 < d) (hC : 0 ≤ C) (hc : c ≤ d)
    (hR : loss d C ≤ R) :
    Damping x (LinearMap.range u.linear) k a c R := by
  intro t r V hv hw D ht
  obtain ⟨z,hz,hq⟩ := h r V hv hw D ht
  refine ⟨u.linear ((f.shift^t) z),LinearMap.mem_range_self _ _,?_⟩
  have hD := lpNorm_nonneg.trans ht.2
  have hy := hh.adjust hi hk hd hC z t (u.converges _)
  have hs := hq t
  rw [map_sub] at hs
  exact (hs.chain hy (by omega)).mono
    ((combine hd hC hz t).trans (loosen hd hC hD hc hR t r a))

end Frame

end

/-! Both moment estimates use the range of the same map. A uniform
bound for the coordinates in terms of root measurements supplies
the left inverse required in the depth argument. -/

section

open Meet.Reading.Orbit.Moment (two_le)

namespace Frame

variable {f : Frame x F}

/-- The two moments use one frame and hence a common range. -/
structure Estimate (f : Frame x F) (k a : ℕ) (c C d e : ℝ) : Prop where
  inverse : f.Inverse d C
  crude : f.Crude k c C e
  defect : f.Decay k d C
  defect_two : f.Decay 2 d C
  high : f.High k a d C
  high_two : f.High 2 a d C

def Lift.Visible (u : f.Lift k α P) (H : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ H*‖u.linear z‖ ∧ ‖z‖ ≤ H*‖x.root (u.linear z)‖

theorem Lift.norm (u : f.Lift k α P) (hk : 2 ≤ k) (z : F) : ‖u.linear z‖ ≤ P*‖z‖ :=
  (two_le hk (u.smooth z).whole.1).trans (u.smooth z).whole.2

def Lift.band (u : f.Lift k α P) (h : f.Estimate k a c C d e)
    (hk : 2 ≤ k) (hd : 0 < d) (hC : 0 ≤ C) (hP : 0 ≤ P) (hv : u.Visible H) :
    Band x k a (min α d) (max (P*H) (loss d C)) where
  space := LinearMap.range u.linear
  smooth := by
    rintro W ⟨z,rfl⟩
    refine (u.smooth z).mono (min_le_left _ _) ?_
    refine (mul_le_mul_of_nonneg_left (hv z).1 hP).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  detected := by
    rintro W ⟨z,rfl⟩
    refine (u.norm hk z).trans ((mul_le_mul_of_nonneg_left (hv z).2 hP).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  second := u.damping h.inverse h.defect_two h.high_two le_rfl hd hC
    (min_le_right _ _) (le_max_right _ _)
  high := u.damping h.inverse h.defect h.high hk hd hC
    (min_le_right _ _) (le_max_right _ _)

end Frame

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
