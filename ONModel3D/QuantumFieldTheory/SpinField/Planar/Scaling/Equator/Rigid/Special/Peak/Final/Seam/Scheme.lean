module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Fix the laws and common wall constants for all intermediate units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

def loss : ℝ := 1/64

theorem loss_pos : 0 < loss := by unfold loss; norm_num

structure Scheme (ν : Construction.Mesh.Grid.Law) where
  B : ℝ
  data : Schedule ν B
  gain : scalePrice ν B
  slope : ℝ
  positive : 0 < slope
  codim : ∀ t, |codim ν t| ≤ slope
  field : data.H = slope*B
  cost : 0 ≤ data.C
  cap : 0 ≤ data.D
  probe : ℝ
  n : ℕ
  separation : Shield.Separation data.N n
  m : ℕ
  value : Transport.Gradient.Value ν B probe m

variable {S : Scheme F.ν}

structure Receiver (F : Frame) (w : Window) (S : Scheme F.ν) (a q M l s : ℝ) : Prop where
  chain : Slice F S.data.C a q M l
  prepared : F.Ready S.data.P l
  sensor : ∀ x : Point 2, ‖x‖ ≤ F.ρ → Wall.Sensor F S.data.P S.probe x
  limit : l ≤ w.u
  small : 2*S.data.P.U*F.ρ ≤ l
  outer : 1 ≤ w.f
  scale : 0 ≤ s
  slow : q ≤ S.data.σ/2
  reference : |F.coefficient 1 0 / a| ≤ S.data.D * exp (loss*s)
  size : (S.n:ℝ) ≤ l*exp F.t

namespace Receiver

variable (h : Receiver F w S a q M l s)
include h

theorem pair (hf : PositiveSource f S.B) (hd : l ≤ d)
    (hz : 10^7*d ≤ ‖F.position z‖) : F.Pairing f z d d S.data.N := by
  have hi := mul_le_mul_of_nonneg_right hd (exp_pos F.t).le
  have hl := h.prepared.radius.trans (h.prepared.room.trans hd)
  exact Frame.pairing S.data.P.free h.prepared.smooth hf.toCompactSource hf.nonneg S.separation
    (h.size.trans hi) (h.prepared.large.trans
      (mul_le_mul_of_nonneg_right hl (exp_pos F.t).le)) (by norm_num at hz; exact hz)

theorem field (hσ : 0 < σ) : PositiveSource (Single.field F w 0 σ 0) S.B :=
  positive S.data.P.free S.gain hσ h.outer

end Receiver

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
