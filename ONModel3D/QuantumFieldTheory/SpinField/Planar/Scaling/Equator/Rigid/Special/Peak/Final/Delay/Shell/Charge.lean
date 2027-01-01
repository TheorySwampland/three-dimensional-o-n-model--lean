module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Shell.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Charge the scalar insertion and the magnetic point to the
screened covariance at the same observation time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window quadratic_lower scalePrice)
open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Source (quadratic quadratic_nonneg)
open scoped Topology

variable {x y : Point 2} {F : Frame} {w : Window} {n : ℕ}
    {σ L m M a b v d q l K H C r B : ℝ}

open Seam (Scheme Receiver width opening open_mem pointCost scaleFee growth k site drive_bound)
open Source.Strong (Placement)
open Equator.Quiet.Profile.Insertion (PositiveSource cut_zero)

variable {E : Scheme F.ν}

def price {ν : Construction.Mesh.Grid.Law} (E : Scheme ν) (C r : ℝ) (n : ℕ) :=
  E.slope*E.B *
    (bound C r E.data.N n * (E.data.full * (opening E)^(-(4:ℝ))) * pointCost E Seam.width)

theorem charge (h : Receiver F w E a q M l v)
    (hσ : 0 < σ) (hw : w.u ≤ opening E) (hL : 1 ≤ L) (hx : L ≤ ‖x‖)
    (h₀ : σ*L^2 ≤ 1) (hf : L ≤ w.f) (hc : 0 ≤ C) (hr : 1 ≤ r)
    (he : Screen F E.B C r L n) :
    |k F w 0 σ x| ≤ price E C r n/L^n*a*growth σ v*
      (1+σ*Source.quadratic x)^(-(9/4:ℝ)) := by
  have ht := hw.trans (open_mem E).2
  have hu := h.limit.trans ht
  have hx' : 1 ≤ ‖-x‖ := by rw [norm_neg]; exact hL.trans hx
  have hp := (pair h hσ hw hL hx h₀ hf hc hr he).cov (h.scalar hσ hw)
    (h.magnetic (h.field hσ) hu (by unfold Seam.width; norm_num) (-x))
  have hd := drive_bound E.gain E.codim hσ w x
  have hb := (abs_nonneg _).trans hd
  have hz : cut w.u (-x) = 0 := cut_zero
    (h.prepared.positive.trans_le h.limit) (by unfold Seam.width at ht; linarith only [ht,hx'])
  simp only [k,mul_zero,exp_zero,one_mul,neg_smul,one_smul,Single.kernel,Single.legMean,
    hz,zero_mul,sub_zero,abs_mul]
  exact (mul_le_mul hd hp (abs_nonneg _) hb).trans_eq (by unfold scaleFee price; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell
end
