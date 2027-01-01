module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Inside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single even transfer controls both the excess over the initial
cutoff and the prediction left at that cutoff. -/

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
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

structure Passage (ν : Construction.Mesh.Grid.Law) (p K W : ℝ) : Prop where
  tail : ∀ ⦃F : Frame⦄, F.ν = ν → F.ρ ∈ Ioc (0:ℝ) (1/10^10) → W ≤ exp F.t →
    ∀ (z : Site), let R := ‖F.position z‖
    W ≤ R → ∀ ⦃f X Y B M J L P H⦄, Meter F R z f X Y B M J L P H →
    |Source.Expansion.raw F (field F R z f) (X * shift z Y) -
      signal F (field F R z f) X Y z 1| ≤ K*M*J*H*P*R^(-p)
  first : ∀ ⦃F : Frame⦄, F.ν = ν → F.ρ ∈ Ioc (0:ℝ) (1/10^10) → W ≤ exp F.t →
    ∀ (z : Site), let R := ‖F.position z‖
    W ≤ R → ∀ ⦃Y P⦄, Distant F R Y P →
    ∀ ⦃X⦄, IsBoundedObservable X → DependsOn X (box (Center.screen F 1) : Set Site) →
      |Gap.pairing F.ν X (shift z Y)| ≤ K*prediction X (Center.screen F 1)*P*R^(-p)

theorem transmit (hg : Center.Remote F.ν p A i j) (hp : 0 < p) (hA : 0 < A)
    (hs : Center.Scale F R C i j) (hz : R = ‖F.position z‖) (hr : C ≤ R)
    (hc : A*20000^p ≤ K) (hy : Distant F R Y P) (hx : IsBoundedObservable X)
    (hd : DependsOn X (box (Center.screen F 1) : Set Site)) :
    |Gap.pairing F.ν X (shift z Y)| ≤ K*prediction X (Center.screen F 1)*P*R^(-p) := by
  have hm := hg rfl hy (hs.separated hz) (hs.start le_rfl)
    (hs.room le_rfl ((one_le_div (zero_lt_one.trans_le hs.pos)).mpr hr)) hx hd
  have hP := (prediction_nonneg ..).trans hy.price
  have he := rpow_le_rpow (by positivity) (hs.fraction le_rfl) hp.le
  have hR := zero_lt_one.trans_le (hs.pos.trans hr)
  rw [mul_one,div_rpow (by norm_num) hR.le,div_eq_mul_inv (20000^p),← rpow_neg hR.le] at he
  refine hm.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hA.le)
      (prediction_nonneg ..)) hP).trans ?_)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (prediction_nonneg ..)) hP) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
