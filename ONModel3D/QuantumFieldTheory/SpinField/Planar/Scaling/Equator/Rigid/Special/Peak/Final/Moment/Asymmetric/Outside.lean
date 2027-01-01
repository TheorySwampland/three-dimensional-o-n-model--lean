module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Spectator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum all exterior increments starting at a fixed fraction of the
distance, preserving the band coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

namespace Meter

variable {N : ℕ} (h : Meter F R z f X Y B M J L P H) (d : Outer.Placement F R z)
include h d

theorem increment (ha : Price.Rate A) (hc : Shield.Packing D N) (hn : N ≤ Center.pin F)
    (hν : IsFreeBoundaryState betaChi F.ν) (hs : 1 ≤ s) (hw : t ∈ Icc s (2*s)) :
    |signal F (field F R z f) X Y z t - signal F (field F R z f) X Y z s| ≤
      D*M*(A*P*(H*s^(-5/4:ℝ)))*J := by
  let g := field F R z f
  have hx := (h.paid s hs).bounded
  have hy := Gap.Infinity.shift_scalar z (show IsScalarProbe Y from
    ⟨h.distant.reading.bounded,⟨_,h.distant.reading.support⟩,h.distant.invariant⟩)
  have hf := h.positive
  have he := Frame.read_change (f := g) d.smooth.1 (hf.toCompactSource.removed F t 0)
    (hf.toCompactSource.removed F s 0) (hx.mul hy.bounded)
  have hh : F.removed t 0 g - F.removed s 0 g = F.band s t 0 g := by
    unfold Frame.band Frame.blank
    abel
  have hm := zero_lt_one.trans_le (Frame.mass_one hν d.smooth.1 hf.toCompactSource hf.nonneg)
  change F.read g (F.removed t 0 g) _ - F.read g (F.removed s 0 g) _ =
    F.read g (F.removed s 0 g) ((X * shift z Y) * (F.weight (F.removed t 0 g - F.removed s 0 g) - 1)) at he
  rw [hh,mul_assoc X] at he
  unfold Frame.read at he
  rw [← sub_div] at he
  have hi := (div_left_inj₀ hm.ne').mp he
  exact (congrArg abs hi).trans_le (pair_bound h d ha hc hn hν hs hw)

theorem compare (ha : Price.Rate A) (hd : Shield.Packing D N) (hn : N ≤ Center.pin F)
    (hν : IsFreeBoundaryState betaChi F.ν) (hc : 1 ≤ C) (hr : C ≤ R) :
    |Source.Expansion.raw F (field F R z f) (X * shift z Y) -
      Center.signal F (field F R z f) X Y z (R/C)| ≤ Outer.factor A D C*M*J*H*P*R^(-5/4:ℝ) := by
  have hp := zero_lt_one.trans_le hc
  have hR := hp.trans_le hr
  have hk := (one_le_div hp).mpr hr
  obtain ⟨T,hT,ht⟩ := Outer.finish h.positive.toCompactSource F hk
  have hP := (prediction_nonneg ..).trans h.price
  have hM := (h.paid 1 le_rfl).nonneg
  have hJ := zero_lt_one.trans_le h.large
  have hL := h.nonneg
  have hc' := hd.pos
  have ha' := ha.pos
  have hs : 0 ≤ D*M*(A*P*H)*J := by positivity
  have hh := Outer.tail_sum (G := Center.signal F (field F R z f) X Y z) hk hT hs
    (fun _ h₁ _ h₂ => (increment h d ha hd hn hν h₁ h₂).trans_eq (by ring))
  unfold Center.signal at hh ⊢
  rw [ht] at hh
  refine hh.trans_eq ?_
  unfold Outer.factor
  rw [div_rpow hR.le hp.le,show (-5/4:ℝ) = -(5/4) by ring,rpow_neg hR.le,rpow_neg hp.le,div_eq_mul_inv,inv_inv]
  ring

end Meter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
