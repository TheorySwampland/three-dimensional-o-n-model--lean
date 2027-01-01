module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiply the near exchange by the partition ratio after taking the difference of the two fields. -/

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


variable {c : Point 2} {U η : ℝ}

theorem near_source (h : SourceData f g B H) (hh : 0 ≤ H) (ht : t ∈ Icc (0:ℝ) 1)
    (hσ : Y.σ ≤ 1/8) (hl : 1 ≤ w.L) (hs : Length F w ω M p R) (hr : 1 ≤ R) :
    F.PairSource Y M p H (R^12) (affine f g t) ω :=
  ⟨h.uniform t ht,hh,fun z _ => regular h hh ht hσ Y.fraction.2 z,
    fun z hz => hs.bounds z (hz.trans (by linarith only [hl])) (hz.trans hr)⟩

theorem early (h : Packet F Y w M a q p C l) (hh : 0 ≤ H)
    (hf : SourceData f g B H) (hs : Length F w ω M p X)
    (hx : 1 ≤ X) (hu : X^12 ≤ U) (hH : H ≤ U) (hj : Suitable F 1 c J)
    (he : F.NearExchange Y M a w.v D p) (hd : 0 ≤ D)
    (hm : Series (4*K) (partition F f g))
    (hr : 100 ≤ R) (hw : 8*Y.W ≤ R)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (i : Fin 3) :
    |Trim.total F w (Trim.early F R⁻¹ J) i (Trim.curve F w a f ω g) t| ≤
      (Near.factor Y.η * (D*U^2) * (8*K))*R^(-Y.η) := by
  have hp : 0 < R := by linarith only [hr]
  have hv : Y.W*R⁻¹ ≤ 1/8 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [hw]
  have hc : R⁻¹ ≤ depth c / 100 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [hr,le_mul_of_one_le_right hp.le (depth_one c)]

  have hs' := fun t ht => near_source hf hh (t := t) ht
    (show Y.σ ≤ 1/8 by linarith only [Y.reserve,Y.small.2]) (h.test.trans h.edge) hs hx
  have h0 := hs' 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,zero_smul,add_zero] at h0
  have h₁ := hs' (t/2) ⟨div_nonneg ht.1 zero_le_two,by linarith only [ht.2]⟩
  have hy := Near.value h he hd (inv_pos.mpr hp) hv hc
    ((one_le_pow₀ hx).trans hu) ((abs_of_nonneg hh).trans_le hH)
    ((abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) _)).trans_le hu)
    h₁ h0 hj i
  rw [← Trim.formula,weighted,abs_mul,rpow_neg hp.le]
  rw [inv_rpow hp.le] at hy
  have hb : |partition F f g t| ≤ 8*K := (series_bound hm ht).trans_eq (by ring)
  exact (mul_le_mul hy hb (abs_nonneg _) ((abs_nonneg _).trans hy)).trans_eq (by ring)

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
