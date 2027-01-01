module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform powers for the two legs, the high series coefficients and the aperture errors. -/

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


open Variation (Power)
open Source.Expansion (counter magnetic)
open Equator.Quiet.Profile.Insertion (dyadicCost dyadicCost_ge)
open Filter

variable {ν : Construction.Mesh.Grid.Law}


namespace Budget

variable {Y : Shell ν B G} (h : Budget Y C H R) (hC : 1 ≤ C) (hB : 0 ≤ B) (hH : 0 ≤ H)
include h hC

theorem high : Power R 16 (schedule Y hB hH (C*R^12) M).high := by
  have hc := G.cost_pos
  have ha := Y.P.wall.pos
  have hm := Source.Expansion.magnetic_pos Y.P
  have hg := (Power.base h.base (by positivity) h.bulk).add
    ((Power.base h.base (by positivity) h.magnetic).mul (h.counting hC))
  rw [show (schedule Y hB hH (C*R^12) M).high =
      Y.P.A*(64^4*G.cost) + 2*B*Source.Expansion.magnetic Y.P*Source.Expansion.counter Y.T G.cost (C*R^12) by
    unfold schedule Schedule.high Schedule.Q Source.Expansion.budget
    dsimp only
    ring]
  exact hg

theorem full : Power R 16 (schedule Y hB hH (C*R^12) M).full :=
  (Power.base h.base (by positivity) h.central).add
    ((Power.base h.base (abs_nonneg _) h.point).mul (h.counting hC))

theorem fee_cost : Power R 16 (schedule Y hB hH (C*R^12) M).fee := by
  have hc : 0 ≤ Source.Expansion.change Y.P Y.T G.cost Y.K H Y.σ := by
    unfold Source.Expansion.change
    positivity
  have ha := Y.P.opening_pos
  have hb := Y.P.crossing_pos
  have hh := (Power.base h.base hc h.fee).add
    ((h.counting hC).mul (Power.base h.base (by positivity) h.opening))
  rw [show (schedule Y hB hH (C*R^12) M).fee =
      Source.Expansion.change Y.P Y.T G.cost Y.K H Y.σ +
      Source.Expansion.counter Y.T G.cost (C*R^12)*(B*(Y.P.opening+Y.P.crossing)) by
    exact congrArg (_ + ·) (mul_assoc _ _ _)]
  exact hh

omit hC in
theorem inverse {F : Frame} (hf : F.ν = ν) (hz : R⁻¹ ≤ ‖F.position z‖) :
    Power R 2 (hole F (hf.symm ▸ Y) z)⁻¹ := by
  subst ν
  have hu := Y.fraction.1
  have hr : 1 ≤ R := by linarith only [h.base]
  have hp := zero_lt_one.trans_le hr
  have hc : R⁻¹ ≤ radius F z := le_min (inv_le_one_of_one_le₀ hr) hz
  have hb := (inv_pos.mpr hp).trans_le hc
  have hd := (inv_le_inv₀ hb (inv_pos.mpr hp)).mpr hc
  rw [inv_inv] at hd
  rw [hole,mul_inv]
  exact (Power.base h.base (inv_pos.mpr hu).le h.gap).mul
    (Power.base h.base (inv_pos.mpr hb).le hd)

end Budget
end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
