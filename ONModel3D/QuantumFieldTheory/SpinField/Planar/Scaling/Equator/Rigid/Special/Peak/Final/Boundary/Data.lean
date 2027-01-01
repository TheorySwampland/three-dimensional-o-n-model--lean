module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Derivative
import Mathlib.Tactic.Linarith

/-! Instantiate the Ward variation data and the separated
point estimate at every active path time. -/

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

variable {m G : ℝ}

def Separated (F : Frame) (w : Window) (s m G : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) (1+3*m), ∀ c : Point 2, ‖c‖ ≤ exp m →
    ∀ d : Point 2, ‖d‖ ≤ exp m → ∀ y : Point 2, 1 ≤ ‖y‖ →
    ∀ J ≥ (1:ℝ), ∀ g, Single.Test J g → |Single.response F w t s c d y g| ≤ G*J

namespace Active

theorem duration (g : Active p E h x) : exp (Spatial.time p.t p.s x p.u) ≤ E := by
  have hi := g.price.duration _ g.domain
  rwa [Band.Chart.clock,Band.Chart.x,original_moving p.t p.pos.le p.path] at hi

theorem time (g : Active p (exp m) h x) :
    Spatial.time p.t p.s x p.u ∈ Icc (0:ℝ) (1+3*m) := by
  have hi := g.price.duration' g.domain
  rwa [Band.Chart.clock,Band.Chart.x,original_moving p.t p.pos.le p.path] at hi

theorem ward (g : Active p E h x) (hb : Optics.Constants F.ν B)
    (hr : Room w B E D₀ E₀ M) (hk : 1 ≤ K) (hc : Controlled K)
    (hj : cost K E h ≤ D₀) :
    Variation.Data F (B^2) D₀ E₀ M (cut w.f) (lengthLog p.t p.s x p.u)
      (Source.Lattice.direction p.t p.s h x p.u) := by
  have he : ‖(0:Point 2)‖ ≤ E := by simpa using zero_le_one.trans g.price.one
  have hL := regular hb g.at_source g.duration hr he
  rw [Spatial.length_eq p.t p.pos]
  have hm : Single.window w 0 = cut w.f := by funext y; simp [Single.window]
  unfold Optics.source at hL
  rw [hm] at hL
  have ht := g.test hk hc
  refine ⟨hL,fun _ hy => optical g.at_source g.duration hr hy,
    (cut_smooth _).of_le (by simp),cut_compact (zero_lt_one.trans_le hr.field),
    (direction_smooth _ _ _ _ g.width.1 g.pole).of_le (by simp),
    fun y => (ht.2.1 y).trans hj,?_⟩
  intro y z
  rw [dist_eq_norm]
  exact (ht.2.2 y z).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))

end Active

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
