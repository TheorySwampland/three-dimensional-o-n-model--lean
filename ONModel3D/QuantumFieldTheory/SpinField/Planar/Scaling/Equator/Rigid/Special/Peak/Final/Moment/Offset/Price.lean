module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A centered numerator uses only one additional power of the coarse working radius. -/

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

theorem price {σ v l R : ℝ} {X Z : ℝ → ℝ} (hσ : 0 < σ) (hr : 1 ≤ R)
    (hv : v ∈ Ioc (0:ℝ) 1) (hl : v^2 ≤ l)
    (hs : Series (R^100*l^(-(14:ℝ))) X) (hm : Series (4*R) Z)
    (ht : ∀ t ∈ Icc (0:ℝ) (1/2), |X t| ≤ R^100*v^(σ/2)) :
    let Y t := X t-X 0*Z t
    let A := 16*R^101
    let d := v^(σ/2)
    Series (A*d^(-(56/σ:ℝ))) Y ∧
      ∀ t ∈ Icc (0:ℝ) (1/2), |Y t| ≤ A*d := by
  intro Y A d
  have hp := hv.1
  have hi := zero_lt_one.trans_le hr
  have hd : d ∈ Ioc (0:ℝ) 1 := ⟨rpow_pos_of_pos hp _,rpow_le_one hp.le hv.2 (half_pos hσ).le⟩
  have hh : l^(-(14:ℝ)) ≤ d^(-(56/σ:ℝ)) := by
    refine (rpow_le_rpow_of_nonpos (pow_pos hp 2) hl (by norm_num : -(14:ℝ) ≤ 0)).trans_eq ?_
    unfold d
    rw [← rpow_natCast_mul hp.le,← rpow_mul hp.le]
    congr 1
    push_cast
    field_simp
    ring
  have h₀ : |X 0| ≤ R^100*d := ht 0 ⟨le_rfl,by norm_num⟩
  have h₁ := one_le_rpow_of_pos_of_le_one_of_nonpos hd.1 hd.2
    (neg_nonpos.mpr (by positivity) : -(56/σ:ℝ) ≤ 0)

  have hd' := hd.1
  have hf (s : ℝ) (hs : d ≤ s) :
      R^100*s + R^100*d*(8*R) ≤ A*s := by
    have hx := hd'.trans_le hs
    have hy := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ R^100*(8*R) by positivity)
    have hu := mul_le_mul_of_nonneg_right hr (show 0 ≤ R^100*s by positivity)
    unfold A
    linarith only [hy,hu,show 0 ≤ R^101*s by positivity]
  constructor
  · refine (hs.sub (hm.scale (X 0))).mono ((add_le_add
      (mul_le_mul_of_nonneg_left hh (by positivity))
      (mul_le_mul h₀ (by linarith only [hi] : 4*R ≤ 8*R)
        (by positivity) (by positivity))).trans (hf _ (hd.2.trans h₁)))
  intro t hu
  have hj : |Z t| ≤ 8*R := (series_bound hm hu).trans_eq (by ring)
  exact (abs_sub ..).trans ((add_le_add (ht t hu)
    ((abs_mul ..).trans_le (mul_le_mul h₀ hj (abs_nonneg _) (by positivity)))).trans
    (hf _ le_rfl))

end Offset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
