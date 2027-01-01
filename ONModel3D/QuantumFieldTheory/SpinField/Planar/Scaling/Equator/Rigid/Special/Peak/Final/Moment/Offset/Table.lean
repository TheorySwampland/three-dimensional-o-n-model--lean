module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two apertures at the same site share every entry of the comparison schedule. -/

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

namespace Offset

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Moment.Trial (Length SourceData Budget schedule)
open Source.Tail (Patch)
open Variation (Power)
open Moment.Endpoint (Mode)

variable (h : Setup F Y w M a q p C l H R f ω g)

namespace Setup
def table (h : Setup F Y w M a q p C l H R f ω g) :=
  schedule Y h.sign h.holder (C*R^12) (F.mass f)

include h

theorem move (hv : v ∈ Icc w.v w.u) : Setup F Y (widen w v) M a q p C l H R f ω g := by
  have hh := h.packet
  refine ⟨⟨hh.small,hh.exponent,hh.budget,hh.time,hh.depth,hh.range,
    hh.aperture.trans hv.1,hh.outer,hv.2,hh.width,hh.test,hh.edge,hh.large,
    hh.smooth,hh.primitive,hh.slice,hh.common⟩,h.data,h.sign,h.holder,?_,h.threshold,h.mass,
    h.lower,h.higher,h.patch⟩
  exact ⟨h.height.bounds⟩

theorem run (hz : Trim.useAt F w i R⁻¹ R z) :
    Moment.Trial.Run F h.table a l q (G.c*M) (Trial.hole F Y z)
      w.u w.v z f g ω (Y.P.C^2) :=
  Trial.run h.packet h.sign h.holder h.data h.height hz (Trial.envelope h.patch rfl)

theorem shifted (hz : Trim.useAt F w i R⁻¹ R z) (hv : v ∈ Icc w.v w.u) :
    Moment.Trial.Run F h.table a l q (G.c*M) (Trial.hole F Y z)
      w.u v z f g ω (Y.P.C^2) :=
  (h.move hv).run (i := i) hz

theorem threshold_one : 1 ≤ R := le_trans (by norm_num) h.threshold.base

theorem exponent : q ≤ 1/8 := by
  obtain ⟨_,hw,_⟩ := h.packet.common
  linarith only [hw.slow,Y.reserve,Y.small.2]

theorem site_price : Power R 16 (Endpoint.cost h.table) := by
  have hp := h.threshold.high h.packet.budget h.sign h.holder (M := F.mass f)

  exact ⟨h.threshold.base,hp.nonneg.trans (le_max_left ..),max_le hp.bound
    (h.threshold.magnetic.trans (le_self_pow₀ h.threshold_one (by norm_num)))⟩

theorem curve_series (hz : Trim.useAt F w i R⁻¹ R z) (e : Mode) :
    Series (R^34*l^(-(14:ℝ))) (Endpoint.curve F w a f ω g e z) := by
  have hh := h.run hz
  have hi := hh.line.ready.positive
  have hv := Power.const h.threshold.base (by norm_num : (0:ℝ) ≤ 8)
    (by norm_num : (8:ℝ) ≤ 2000)
  have hm := Power.base h.threshold.base (sq_nonneg _) h.mass
  refine (Endpoint.measured hh.line h.patch rfl e).mono ?_
  rw [mul_right_comm _ (l^(-(14:ℝ)))]
  exact mul_le_mul_of_nonneg_right ((hv.mul (h.site_price.pow 2)).mul hm).bound
    (rpow_nonneg hi.le _)

end Setup
end Offset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
