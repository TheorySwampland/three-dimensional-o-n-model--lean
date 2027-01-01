module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compactly supported field change leaves the other scalar mark unchanged. -/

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

namespace Guard

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Moment.Trial (Length SourceData Budget schedule hole stage coupled source_zero regular)
open Source.Cloud (leg)
open Equator.Quiet.Profile.Insertion (cut_zero)
open Variation (Power)

variable {c : Point 2}


theorem away (hg : Test 1 x g) (hy : 1 < dist c x) (t : ℝ) :
    affine f g t c = f c := by
  have h : g c = 0 := by
    by_contra hh
    exact hy.not_ge ((dist_comm c x).le.trans (Chart.near_support hg hh))
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h,mul_zero,add_zero]

theorem fixed (hg : Test 1 x g) (hz : 10 ≤ dist (F.position z) x)
    (hu : u ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    leg F a u z (affine f g t) ω = leg F a u z f ω := by
  have h : F.removed u z (affine f g t) = F.removed u z f := by
    funext y
    rw [Frame.removed,Frame.removed]
    rcases lt_or_ge 1 (dist y x) with hy|hy
    · rw [away hg hy]
    have hd : 4*u ≤ ‖y-F.position z‖ := by
      rw [← dist_eq_norm,dist_comm]
      linarith only [dist_triangle (F.position z) y x,hz,hu.2,hy]
    rw [cut_zero hu.1 hd,mul_zero,mul_zero]
  unfold leg Frame.insert
  rw [h,away hg (by linarith only [hz] : 1 < dist (F.position z) x)]

theorem limits (h : Packet F Y w M a q p C l) :
    w.a ∈ Ioc (0:ℝ) 1 ∧ w.u ∈ Ioc (0:ℝ) 1 ∧ w.v ∈ Ioc (0:ℝ) 1 := by
  have hv := (exp_pos _).trans_le (h.range.trans h.aperture)
  have hu := hv.trans_le h.inner
  have ha := pos_of_mul_pos_right (hu.trans_le h.outer) Y.fraction.1.le
  have hh := h.outer.trans ((mul_le_of_le_one_right Y.fraction.1.le h.width).trans
    (Y.fraction.2.trans (by unfold δ; norm_num : δ ≤ 1)))
  exact ⟨⟨ha,h.width⟩,⟨hu,hh⟩,hv,h.inner.trans hh⟩

theorem clearance (h : Packet F Y w M a q p C l) (hz : w.a ≤ ‖F.position z‖) :
    let k := δ*Trial.radius F z
    0 < k ∧ 10^7*k ≤ 1 ∧ 10^7*k ≤ ‖F.position z‖ ∧ l ≤ k := by
  intro k
  have hh := (stage h hz).2.1
  have hp := (exp_pos _).trans_le h.range
  have hl : l ≤ k := (hh.1.trans hh.2).trans
    (mul_le_mul_of_nonneg_right Y.fraction.2 (le_min zero_le_one (norm_nonneg _)))
  have he : 10^7*k = Trial.radius F z := by
    unfold k δ
    ring
  rw [he]
  exact ⟨hp.trans_le hl,min_le_left ..,min_le_right ..,hl⟩

end Guard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
