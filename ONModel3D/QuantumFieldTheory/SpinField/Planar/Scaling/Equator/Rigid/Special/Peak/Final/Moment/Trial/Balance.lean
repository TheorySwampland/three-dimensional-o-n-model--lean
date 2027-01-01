module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single polynomial comparison radius beats the entire fourth-volume charge. -/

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


variable {n : ℕ}

theorem fourth (hb : Power R 2 b⁻¹) (hp : 0 < b) :
    Power R 8 (b^(-(4:ℝ))) := by
  rw [rpow_neg hp.le,show b^(4:ℝ) = b^(4:ℕ) by norm_cast,← inv_pow]
  exact hb.pow 4

theorem amount_le (hK : Power R 1 K) (hn : Power R 1 S.N)
    (hs : Power R 16 S.high) (hf : Power R 16 S.full)
    (hp : 0 < b) (hb : Power R 2 b⁻¹) :
    amount S K b (R^n)⁻¹ ≤ R^((53+14*n:ℕ):ℝ) := by
  have hr := zero_lt_one.trans_le hK.one
  have hv := hf.mul (fourth hb hp)
  have hu := (hn.mul hv).mul hv
  have h₄ : Power R 1 4 := Power.const hK.large (by norm_num) (by norm_num)
  have h₈ : Power R 1 8 := Power.const hK.large (by norm_num) (by norm_num)
  have hi : Power R n (R^n) := ⟨hK.large,by positivity,le_rfl⟩
  have he := (((h₈.mul (hs.pow 2)).mul (hi.pow 14)).add (h₄.mul hu)).mul hK
  rw [amount,rpow_neg (by positivity : 0 ≤ (R^n)⁻¹),show ((R^n)⁻¹)^(14:ℝ) =
    ((R^n)⁻¹)^(14:ℕ) by norm_cast,inv_pow,inv_inv,rpow_natCast]
  exact (he.weaken (show max (1+16*2+n*14) (1+(1+(16+2*4)+(16+2*4)))+1+1 ≤
    53+14*n by omega)).bound

theorem loss_le (hK : Power R 1 K) (hn : Power R 1 S.N)
    (hs : Power R 16 S.fee) (hf : Power R 16 S.full)
    (hp : 0 < b) (hb : Power R 2 b⁻¹) (he : 65 ≤ (n:ℝ)*(S.σ/2)) :
    loss S K b (R^n)⁻¹ ≤ R^(-(8:ℝ)) := by
  have hr := zero_lt_one.trans_le hK.one
  have h₈ : Power R 1 8 := Power.const hK.large (by norm_num) (by norm_num)
  have hu := ((((hn.mul hs).mul hf).add ((hn.mul (hs.add hf)).mul hs)).mul
    (h₈.mul hK)).mul (hb.pow 10)
  have ht : 0 ≤ R := hr.le
  rw [loss,rpow_neg hp.le,show b^(10:ℝ) = b^(10:ℕ) by norm_cast,← inv_pow]
  refine (mul_le_mul_of_nonneg_right hu.bound (by positivity :
    0 ≤ ((R^n)⁻¹)^(S.σ/2))).trans ?_
  change R^(57:ℕ) * _ ≤ _
  rw [← rpow_natCast,inv_rpow (pow_nonneg ht n),← rpow_neg (pow_nonneg ht n),← rpow_natCast R n,
    ← rpow_mul ht,← rpow_add hr]
  exact rpow_le_rpow_of_exponent_le hK.one (by push_cast; linarith only [he])

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
