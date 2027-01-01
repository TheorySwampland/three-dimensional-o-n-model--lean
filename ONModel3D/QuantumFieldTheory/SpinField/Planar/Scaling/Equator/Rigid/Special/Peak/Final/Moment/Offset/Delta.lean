module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true directional derivative is stable when opening the second aperture by a bounded power. -/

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

variable {ν : Construction.Mesh.Grid.Law}

def Delta (Y : Shell ν B G) (A : ℝ) : Prop :=
  ∀ {F : Frame} (he : F.ν = ν) {w : Window} {M a q p C l H R : ℝ}
    {f ω g : Point 2 → ℝ} {v : ℝ}, Setup F (he.symm ▸ Y) w M a q p C l H R f ω g →
      IsBoundedObservable F.A → v ∈ Icc w.v w.u → v^2 ≤ l →
      ∀ J, (∀ z, |J z| ≤ 1) → ∀ i,
        |derivative F (widen w v) a f ω J i g - derivative F w a f ω J i g| ≤
          A*R^101*v^(Y.σ/4)

theorem delta (Y : Shell ν B G) : ∃ A ≥ (1:ℝ), Delta Y A := by
  obtain ⟨A,hA,ha⟩ := Interpolate.single (56/Y.σ) (by norm_num : (0:ℝ)<1/2)
  refine ⟨32*A,by linarith only [hA],?_⟩
  intro F he w M a q p C l H R f ω g v h hA' hv hl J hj i
  subst ν
  change Setup F Y w M a q p C l H R f ω g at h
  have hi := zero_lt_one.trans_le h.threshold_one
  have hp := (exp_pos _).trans_le h.packet.range
  have hr := hp.trans_le (h.packet.aperture.trans hv.1)
  have hb := (Guard.limits h.packet).2.1.2
  have hm : Series (4*R) (partition F f g) :=
    (Trial.envelope (S := h.table) h.patch rfl).mass.mono
      (mul_le_mul_of_nonneg_left h.mass (by norm_num))

  have hf := h.rates hv hj i (false,false)
  obtain ⟨hs,ht⟩ := price Y.holder.1 h.threshold_one ⟨hr,hv.2.trans hb⟩ hl hf.1 hm hf.2
  have hu := ha (by positivity) ⟨rpow_pos_of_pos hr _,
    rpow_le_one hr.le (hv.2.trans hb) (half_pos Y.holder.1).le⟩ hs ht
  have hd := hu.derivative (derivative_center h.patch.smooth hA'
    h.patch.base.toCompactSource h.patch.direction.toCompactSource hm)
  rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2),div_le_iff₀ two_pos,
    ← rpow_mul hr.le,show Y.σ/2*(1-1/2) = Y.σ/4 by ring] at hd
  exact hd.trans_eq (by ring)

end Offset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
