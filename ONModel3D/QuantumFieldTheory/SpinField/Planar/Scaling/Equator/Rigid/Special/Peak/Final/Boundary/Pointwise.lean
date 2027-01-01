module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Account for the common outer weight only after
integrating the motion and the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

def weight (E : ℝ) := ((3:ℝ)^6 * E^6) * E^3

theorem Active.outer_bound (g : Active p E h x) :
    |outer p.t p.s p.n x p.u| ≤ weight E := by
  have hs := p.pos
  have he := zero_lt_one.trans_le g.price.one
  have hb := breadth_pos p.t p.pos x p.path.1
  have hp := Source.Cap.window_range p.n (atPoint p.s x)
  have hj := J_pos p.pos.le x p.path.1
  rw [outer,probeFactor_eq,Real.exp_ofNat_mul,abs_of_nonneg (by have := hp.1; positivity)]
  refine (mul_le_of_le_one_left (by positivity) hp.2).trans ?_
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le p.unit_time 6)
    (pow_le_pow_left₀ hj.le ((p.J_le g.gate).trans g.price.large) 6)
    (by positivity) (by positivity)) (pow_le_pow_left₀ (inv_pos.mpr hb).le g.units.2 3)
      (by positivity) (by positivity)

variable {J₀ m G ε : ℝ}

def payment (B E R G J₀ J ε : ℝ) :=
  weight E * (2*delay B E R G J₀ J + residual B E R G J ε)

namespace Local

variable (l : Local F w M D₀ E₀ B K J₀ m n h G ε t s)
include l

theorem pointwise :
    Spatial.Pointwise F w n t s h (payment B (exp m) w.f G J₀ (cost K (exp m) h) ε) := by
  intro x hx
  have ho := (l.active hx (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)).outer_bound
  rw [abs_mul]
  exact mul_le_mul ho (l.difference hx) (abs_nonneg _) (by unfold weight; positivity)

theorem nonneg :
    0 ≤ payment B (exp m) w.f G J₀ (cost K (exp m) h) ε := by
  have h₁ := nonnegative l.constant.price.1 l.shell.one
    (show 0 ≤ J₀*exp m from mul_nonneg (zero_le_one.trans l.step) (exp_pos _).le)
  have h₂ := nonnegative l.constant.price.1 l.shell.one
    (show 0 ≤ 250*(exp m)^2 by positivity)
  have h₃ := l.control
  have h₄ := l.residual
  have h₅ := l.shell.pos
  have h₆ := l.sensor.1
  have h₇ := zero_lt_one.trans_le l.size
  unfold payment delay Boundary.residual weight cost
  positivity

end Local

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
