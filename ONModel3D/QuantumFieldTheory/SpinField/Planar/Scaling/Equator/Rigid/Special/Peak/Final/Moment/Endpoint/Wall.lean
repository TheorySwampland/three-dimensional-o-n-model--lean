module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Scalar
import Mathlib.Tactic.Linarith

/-! Wall bounds that retain the summable powers for a scalar and a point. -/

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

namespace Endpoint

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Moment.Trial (Run)
open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Equator.Quiet.Profile.Price (Paid)

variable {ν : Construction.Mesh.Grid.Law} {j : Site} {d e V : ℝ}

variable {f' : Point 2 → ℝ} (h : Line F S a l q X b u v z f 0 ω)
include h

theorem leg (hj : j ∈ ({0,z} : Finset Site)) (hq : q ≤ 1/8)
    (hf : PositiveSource f' B) (hr : Source.Cloud.Regular f' (F.position j) S.σ S.H b)
    (hw : r ∈ Icc l b) :
    Paid (F.region j (S.T.margin*b)) (F.site f') (Source.Cloud.leg F a r j f' ω)
      (S.full*b^(-(25/8:ℝ))) := by
  have hc := Source.Expansion.counter_le h.slice (h.unit j hj)
    (show b ∈ Icc l b from ⟨hw.1.trans hw.2,le_rfl⟩) h.range.1.2 S.T
  have hs := h.slice
  have he := ((hs.chain S.T).slice le_rfl h.range.1.2).endpoint h.ready rfl h.small
    S.exponent h.slow hs.sign hs.scale hs.small S.edge S.pos hf S.holder hr ω hw
  have hm : S.T.margin*b ∈ Icc b 1 :=
    ⟨le_mul_of_one_le_left h.range.1.1.le (by linarith only [S.T.margin_ge] : 1 ≤ S.T.margin),by linarith only [h.small]⟩
  exact (he.1.smul a⁻¹).mono
    (short S.P S.T hs.size h.range.1 hm hq hs.error hc (Source.Expansion.counter_nonneg ..))

theorem magnetic (hf : PositiveSource f' B) (j : Site) :
    Paid (F.region j (S.T.margin*b)) (F.site f') (F.point (F.position j))
      (S.P.magnetic*b^(-(3/4:ℝ))) := by
  have hb := le_mul_of_one_le_left h.range.1.1.le (by linarith only [S.T.margin_ge] : 1 ≤ S.T.margin)
  have hl := h.ready.extend ((h.left.1.trans h.left.2).trans hb) h.small
  exact (hl.paid_magnetic hf j).mono (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos h.range.1.1 hb (by norm_num)) S.P.magnetic_pos.le)

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
