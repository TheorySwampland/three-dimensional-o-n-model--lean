module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Bound
import Mathlib.Tactic.Ring

/-! The product is compared before centering. Its two one-point
terms can then be priced at a distant wall, independently of the
distance between the two sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Price (Paid)
open Rigid.Special.Source.Insertion (mean_sub mean_smul mass_pos)

variable {F : Frame} {z : Site} {d D u v A E G M N J : ℝ} {f ω : Point 2 → ℝ}
    {X Y Z : Observable} {I : Finset Site}

theorem Pairing.separate (p : F.Pairing f z d d D)
    (h₁ : Paid (F.region 0 d) (F.site f) (F.insert u 0 f ω - X) E)
    (h₂ : Paid (F.region z d) (F.site f) (F.insert v z f ω - Y) G)
    (ha : Paid (F.region 0 d) (F.site f) X A)
    (hb : Paid (F.region z d) (F.site f) Y A)
    (hj : Paid I (F.site f) (X*Y - Z) J)
    (hm : |F.mean f (F.insert u 0 f ω)| ≤ M)
    (hn : |F.mean f (F.insert v z f ω)| ≤ N) :
    |F.pair u v z f ω - F.mean f Z| ≤
      ((D+1)*E*(G+A) + (D+1)*A*G) + J + M*N := by
  let U := F.insert u 0 f ω
  let V := F.insert v z f ω
  have hu : IsBoundedObservable U := (h₁.apply ha).bounded
  have hv : IsBoundedObservable V := (h₂.apply hb).bounded
  have hw := covered_weight p.smooth p.compact
  have hy : IsBoundedObservable (X*Y) := ha.bounded.mul hb.bounded
  have ht : IsBoundedObservable Z := by
    simpa only [sub_add_cancel] using hj.symm.bounded.add hy
  have he : F.pair u v z f ω - F.mean f Z =
      (F.mean f ((U-X)*V) + F.mean f (X*(V-Y))) +
        F.mean f (X*Y-Z) - F.mean f U * F.mean f V := by
    change F.mean f (U*V) - F.mean f U * F.mean f V - F.mean f Z = _
    rw [sub_mul U,mul_sub X,mean_sub (X := U*V) (Y := X*V) hw (hu.mul hv) (ha.bounded.mul hv),
      mean_sub (X := X*V) hw (ha.bounded.mul hv) hy,mean_sub hw hy ht]
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (p.joint h₁ (h₂.apply hb))
      (p.joint ha h₂))) (paid_mean p.free p.smooth p.compact p.nonneg hj))) ?_)
  rw [abs_mul]
  exact mul_le_mul hm hn (abs_nonneg _) ((abs_nonneg _).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
