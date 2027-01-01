module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one schedule from the initial shell. Its comparison aperture follows the actual separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Trial

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


def schedule {ν : Construction.Mesh.Grid.Law} (Y : Shell ν B G)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (D M : ℝ) : Schedule ν B :=
  ⟨Y.P,Y.T,G.cost,Y.K,H,D,M,Y.D,Y.σ,
    hB,Y.edge,Y.edge_pos,hH,Y.separate.pos.le,Y.holder⟩

def radius (F : Frame) (z : Site) := min 1 ‖F.position z‖

def hole (F : Frame) (Y : Shell F.ν B G) (z : Site) :=
  Y.μ * radius F z

theorem source_zero (h : SourceData f g B H) :
    PositiveSource f B := by
  simpa only [affine,zero_smul,add_zero] using h.uniform 0 ⟨le_rfl,zero_le_one⟩

theorem regular (h : SourceData f g B H) (hh : 0 ≤ H) (ht : t ∈ Icc (0:ℝ) 1)
    (hσ : Y.σ ≤ 1/8) (hb : b ≤ δ) (j : Site) :
    Source.Cloud.Regular (affine f g t) (F.position j) Y.σ H b := by
  intro y hy
  have hs : dist y (F.position j) ≤ 1 := by unfold δ at hb; linarith only [hy,hb]
  rcases eq_or_ne y (F.position j) with rfl|he
  · rw [sub_self,abs_zero]
    exact mul_nonneg hh (rpow_nonneg dist_nonneg _)
  exact (h.holder t ht y _ hs).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hs hσ) hh)

theorem stage (h : Packet F Y w M a q p C l) (hz : w.a ≤ ‖F.position z‖) :
    w.u ∈ Icc l (hole F Y z) ∧ w.v ∈ Icc l (hole F Y z) ∧
    hole F Y z ≤ δ ∧ 8*(Y.T.margin*hole F Y z) ≤ 1 ∧
      20*hole F Y z ≤ dist (F.position 0) (F.position z) := by
  have hp := Y.fraction.1
  have hr : 0 ≤ radius F z := le_min zero_le_one (norm_nonneg _)
  have hx : w.a ≤ radius F z := le_min h.width hz
  have hs := h.outer.trans (mul_le_mul_of_nonneg_left hx hp.le)
  have he := mul_le_mul_of_nonneg_right Y.fraction.2 hr
  have hu : hole F Y z ≤ δ := he.trans
    (mul_le_of_le_one_right (by unfold δ; norm_num) (min_le_left ..))
  have ht : Y.T.margin*hole F Y z ≤ δ := by
    rw [hole,← mul_assoc,Y.ratio]
    exact mul_le_of_le_one_right (by unfold δ; norm_num) (min_le_left ..)
  refine ⟨⟨h.aperture.trans h.inner,hs⟩,⟨h.aperture,h.inner.trans hs⟩,hu,?_,?_⟩
  · unfold δ at ht
    linarith only [ht]
  rw [Frame.position_zero,dist_zero_left,hole,← mul_assoc]
  exact (mul_le_of_le_one_left hr (by
    have := Y.fraction.2
    unfold δ at this
    linarith only [this])).trans (min_le_right ..)

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
