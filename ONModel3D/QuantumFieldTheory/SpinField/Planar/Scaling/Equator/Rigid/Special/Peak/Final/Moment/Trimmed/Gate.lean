module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Read
import Mathlib.Tactic.Linarith

/-! The common visit and the physical scaling identity survive a simultaneous reduction of the two outer gates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)

variable {F : Frame} {B : ℝ} {G : Primitive.Control} {Y : Shell F.ν B G}
    {w : Window} {M a q p C l ℓ : ℝ}

theorem Packet.shrink (h : Packet F Y w M a q p C l) (hℓ : 1 ≤ ℓ) (hl : ℓ ≤ w.L) :
    Packet F Y (shrink w ℓ) M a q p C l :=
  ⟨h.small,h.exponent,h.budget,h.time,h.depth,h.range,h.aperture,h.outer,h.inner,h.width,
    hℓ,le_rfl,show 4*ℓ ≤ exp (G.c*M/4) from
      (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4)).trans h.large,
    h.smooth,h.primitive,h.slice,h.common⟩

theorem Unit.window_shrink (w : Window) (B ℓ : ℝ) :
    Unit.window B (shrink w ℓ) = shrink (Unit.window B w) (ℓ/B) := rfl

theorem Unit.read_change (h : 0 < B) (F : Frame) (w : Window)
    (ω g : Point 2 → ℝ) (ℓ : ℝ) (i : Fin 3) :
    read (Unit.frame F B) (Unit.window B w) (Unit.lengths B ω) (Unit.test B g) i -
      read (Unit.frame F B) (shrink (Unit.window B w) (ℓ/B))
        (Unit.lengths B ω) (Unit.test B g) i =
      B^2 * (read F w ω g i - read F (shrink w ℓ) ω g i) := by
  rw [← Unit.window_shrink, Unit.reading h,Unit.reading h,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
