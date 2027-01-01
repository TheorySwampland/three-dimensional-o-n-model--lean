module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Opening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Open both holes in one covariance estimate without separating the contact subtraction. -/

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

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

def error (C E B : ℝ) := C*E*B+C*(E+B)*E

def sample (F : Frame) (w : Window) (σ u : ℝ) (x : Point 2) :=
  linked F u (Single.field F w 0 σ 0) (mark F u) (site F x) F.bare

structure Budget (S : Scheme ν) (a b d σ s u B E : ℝ) : Prop where
  bulk : a*scaleFee S b σ s ≤ B
  spin : pointCost S d ≤ B
  change : insertionFee S a b σ s u ≤ E
  bare : bareCost S u ≤ E

namespace Aperture

variable (h : Aperture F w S a q M l s b d u)
include h

theorem distant (hx : 10^8*d ≤ ‖x‖) :
    10^7*d ≤ ‖F.position (site F x)‖ := by
  have he := (h.prepared.radius.trans h.prepared.room).trans (h.below.trans h.larger)
  linarith only [he,hx,h.offset x,norm_le_norm_sub_add x (F.position (site F x)),
    h.prepared.smooth]

theorem separate (hx : 10^8*d ≤ ‖x‖) :
    10*(u+u) ≤ dist (F.position 0) (F.position (site F x)) := by
  rw [Frame.position_zero,dist_zero_left]
  linarith only [h.distant hx,h.larger,h.prepared.positive,h.below]

theorem point {E : ℝ} (he : Budget S a b d σ s u B E)
    (hσ : 0 < σ) (hx : 10^8*d ≤ ‖x‖) :
    |Single.point F w 0 σ 0 x - sample F w σ u x| ≤ error S.data.N E B := by
  obtain ⟨hi,hj⟩ := h.fees hσ
  have hf := h.field hσ
  have hu := h.prepared.positive.trans_le h.below
  have hl := h.below.trans h.larger
  have ht : 8*u ≤ 1 := by linarith only [h.larger,h.smallWall]
  have hh := h.narrow.trans (pow_le_pow_of_le_one hu.le
    (by linarith only [ht] : u ≤ 1) (by decide : 3 ≤ 4))
  have hb := (h.bare hf h.below ht hh x).extend (F.region_mono _ h.larger)
  have hv := h.magnetic hf hl h.smallWall x
  have ha := Source.Cloud.cov_error (h.pair hf hl (h.distant hx)) (hi.mono he.bulk)
    (hv.mono he.spin) (hj.mono he.change) (hb.mono he.bare)
  have ho := Equator.Quiet.Profile.Insertion.cut_zero
    (h.prepared.positive.trans_le h.limit)
    (by linarith only [h.inside.1,h.larger,hx,hu] : 4*w.u ≤ ‖x‖)
  rw [Real.dist_eq] at ha
  simp only [Single.point,Single.legMean,ho,zero_mul,sub_zero]
  exact ha

end Aperture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
