module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the local derivative of the source at the endpoint of the comparison interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile (gain gain_pos codim)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open QFTInfra.Foundation (Point)

namespace Chart

variable {F : Frame} {w : Window} {B C K L ρ m u r : ℝ}
    {g ω : Point 2 → ℝ} {c x y z : Point 2}

def cost (K : ℝ) := 11*K*K+10*K+K

theorem cost_ge (h : 1 ≤ K) : K ≤ cost K := by
  have := zero_lt_one.trans_le h
  exact le_add_of_nonneg_left (by positivity)

variable (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
include h s d

theorem driven (w : Window) (z : Point 2) :
    |drive F (F.source (cut w.f) ω) ω z| ≤ K * (amplitude K ρ * tail L c z) := by
  rw [drive,abs_mul,abs_neg]
  exact mul_le_mul (h.slope _) (source h s d _ _) (abs_nonneg _) (zero_le_one.trans h.price.1)

theorem change (hw : 1 ≤ w.f) (hd : dist y z ≤ 1) :
    |drive F (F.source (cut w.f) ω) ω y - drive F (F.source (cut w.f) ω) ω z| ≤
      ((11*K*K+10*K)*(amplitude K ρ * tail L c z))*dist y z^(1/8:ℝ) := by
  have hh := h.change (F.t+ω y) (F.t+ω z)
  rw [add_sub_add_left_eq_sub] at hh
  have hu : |-codim F.ν (F.t+ω y) - -codim F.ν (F.t+ω z)| ≤
      10*K*dist y z^(1/8:ℝ) := by
    rw [neg_sub_neg,abs_sub_comm]
    exact hh.trans ((mul_le_mul_of_nonneg_left (s.smooth _ _ hd)
      (zero_le_one.trans h.price.1)).trans_eq (by rw [div_one]; ring))
  exact (Optics.product ((abs_neg _).trans_le (h.slope _)) (source h s d w z)
    (local_price h s d hw hd) hu).trans_eq (by ring)

theorem effect (hw : 1 ≤ w.f) (hg : Test 1 x g) (hd : dist y z ≤ 1) :
    |driveTest F (F.source (cut w.f) ω) ω g y - driveTest F (F.source (cut w.f) ω) ω g z| ≤
      cost K * (amplitude K ρ * tail L c z) * dist y z^(1/8:ℝ) := by
  have hi := hg.smooth y z
  rw [div_one] at hi
  rw [driveTest,Pi.mul_apply,Pi.mul_apply,mul_comm _ (g y),mul_comm _ (g z)]
  exact (Optics.product (hg.bounded y) (driven h s d w z) (change h s d hw hd)
    (M := (11*K*K+10*K)*(amplitude K ρ * tail L c z))
    (show |g y-g z| ≤ 1*dist y z^(1/8:ℝ) by rwa [one_mul])).trans_eq (by unfold cost; ring)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
