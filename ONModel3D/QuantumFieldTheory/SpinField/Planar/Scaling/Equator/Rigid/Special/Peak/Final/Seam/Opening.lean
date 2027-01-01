module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Replace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Price both the measured insertion and the error of changing its aperture in the moving unit. -/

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

structure Aperture (F : Frame) (w : Window) (S : Scheme F.ν) (a q M l s b d u : ℝ) : Prop
    extends Receiver F w S a q M l s where
  shape : S.data.T.margin*b = d
  smallWall : 8*d ≤ 1
  smallSource : 34*b ≤ 1
  inside : u ∈ Icc w.u b
  narrow : F.ρ ≤ u^4

def insertionFee (S : Scheme ν) (a b σ s u : ℝ) :=
  a*(changeFee S b σ s u + spare S u s)

namespace Aperture

variable (h : Aperture F w S a q M l s b d u)
include h

theorem larger : u ≤ d := by
  have hi := (h.prepared.positive.trans_le h.limit).trans_le h.inside.1
  have ht := S.data.T.margin_mul (hi.le.trans h.inside.2)
  linarith only [hi,h.inside.2,h.shape,ht]

theorem below : l ≤ u := h.limit.trans h.inside.1

theorem fees (hσ : 0 < σ) :
    let f := Single.field F w 0 σ 0
    let X := F.insert w.u 0 f (Single.length 0 σ 0)
    Paid (F.region 0 d) (F.site f) X (a*scaleFee S b σ s) ∧
      Paid (F.region 0 d) (F.site f) (X-F.mask u 0 f (mark F u)) (insertionFee S a b σ s u) := by
  intro f X
  have hp := h.cost hσ h.shape h.smallWall h.smallSource (h.inside.1.trans h.inside.2)
  have he := h.replace hσ h.below (by linarith only [h.larger,h.smallWall]) h.narrow
  have hi := hp.1.smul a
  have hj := ((hp.2 u h.inside).trans (he.extend (F.region_mono _ h.larger))).smul a
  have ha := h.chain.size
  simp only [Source.Expansion.actual,Source.Cloud.leg,smul_sub,smul_inv_smul₀ ha.ne',abs_of_pos ha] at hi hj
  exact ⟨hi,hj⟩

theorem central (hσ : 0 < σ) :
    let f := Single.field F w 0 σ 0
    |Single.one F w 0 σ 0 - F.mean f (F.mask u 0 f (mark F u))| ≤
      insertionFee S a b σ s u := by
  intro f
  obtain ⟨hi,hj⟩ := h.fees hσ
  have hf := h.field hσ
  have hh := Frame.paid_mean S.data.P.free h.prepared.smooth hf.toCompactSource hf.nonneg hj
  rw [Source.Insertion.mean_sub (Frame.covered_weight h.prepared.smooth hf.toCompactSource)
    hi.bounded (hj.symm.apply hi).bounded] at hh
  exact hh

end Aperture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
