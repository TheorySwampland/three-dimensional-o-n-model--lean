module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate the two shell bounds in the moving chart.
One is used while the special generator runs, the other
while translating the cutoff at the endpoint. -/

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

def moved (F : Frame) (w : Window) (p : Band.Chart) (x c : Point 2) (t : ℝ) :=
  F.source (Adjustment.slope w c t) (lengthLog p.t p.s x p.u)

namespace Active

variable (g : Active p E h x)
include g

theorem length_bound (y : Point 2) :
    (1+‖y‖)^2 ≤ Optics.cost E * exp (lengthLog p.t p.s x p.u y) := by
  rw [Spatial.length_eq p.t p.pos]
  exact g.at_source.radius y

theorem rim_price (hb : Optics.Constants F.ν B) (hw : Shell w E) :
    (∫ y, |Carry.rim F w p.t p.s x p.u y|) ≤
      shellCost B E (250*E^2) * w.f^(-(1/4:ℝ)) := by
  let V := Carry.speed (b p.t p.s x)
  have hi (y : Point 2) (hy : ‖y‖ ≤ 5*w.f) : ‖V y‖ ≤ (250*E^2)*w.f^2 := by
    exact (special_speed _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left g.coefficient
      (by norm_num : (0:ℝ) ≤ 10)) (pow_le_pow_left₀ (norm_nonneg _) hy 2)
      (sq_nonneg _) (by positivity)).trans_eq (by ring))
  have hd : ‖(0:Point 2)‖ ≤ E := by simpa using zero_le_one.trans hw.one
  simpa only [edge,add_zero,Carry.rim,Carry.edge,V] using
    shell_estimate hb hw hd g.length_bound (by positivity : 0 ≤ 250*E^2) hi

theorem translated_price (hb : Optics.Constants F.ν B) (hw : Shell w E)
    {c : Point 2} (hc : ‖c‖ ≤ E) (hk : 1 ≤ K) (ht : |deriv smoothTransition t| ≤ K) :
    (∫ y, |moved F w p x c t y|) ≤ shellCost B E (K*E) * w.f^(-(1/4:ℝ)) := by
  have hi := (Adjustment.offset_bound c t).trans hc
  have he := zero_le_one.trans hw.one
  have hh := zero_le_one.trans hk
  refine shell_estimate hb hw hi g.length_bound (mul_nonneg hh he)
    (V := fun _ => Adjustment.velocity c t) fun y _ => ?_
  rw [Adjustment.velocity,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul ht hc (norm_nonneg _) hh).trans (le_mul_of_one_le_right
    (mul_nonneg hh he) (one_le_pow₀ (hw.one.trans hw.room)))

theorem away (hw : Shell w E) {d V : Point 2} (hd : ‖d‖ ≤ E)
    (hv : fderiv ℝ (cut w.f) (y+d) V ≠ 0) :
    cut w.u y = 0 ∧ 1 ≤ ‖y‖ ∧ Source.Lattice.direction p.t p.s h x p.u y = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := hw.outside (hw.support hd hv).1
  exact ⟨h₁,h₂,by_contra fun ha => h₃.not_ge (g.compact ha)⟩

theorem edge_zero (hw : Shell w E)
    (hv : fderiv ℝ (cut w.f) y (Carry.speed (b p.t p.s x) y) ≠ 0) :
    cut w.u y = 0 ∧ 1 ≤ ‖y‖ ∧ Source.Lattice.direction p.t p.s h x p.u y = 0 :=
  g.away hw (d := 0) (V := Carry.speed (b p.t p.s x) y)
    (by simpa using zero_le_one.trans hw.one) (by simpa using hv)

end Active

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
