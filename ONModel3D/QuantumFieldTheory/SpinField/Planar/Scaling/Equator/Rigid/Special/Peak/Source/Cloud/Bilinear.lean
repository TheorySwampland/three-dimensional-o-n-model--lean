module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Track the error at each end of a connected pair with the
other end kept as a whole. This avoids separate bounds on the
diverging local counterterms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open Source.Insertion (cov cov_comm mean_smul mean_sub)

variable {F : Frame} {f : Point 2 → ℝ} {X Y Z W : Observable}

theorem cov_smul (F : Frame) (f : Point 2 → ℝ) (c : ℝ) (X Y : Observable) :
    cov F f (c • X) Y = c * cov F f X Y := by
  rw [cov,cov,smul_mul_assoc,mean_smul,mean_smul,mul_sub,mul_assoc]

theorem cov_sub (hw : IsBoundedObservable (F.weight f))
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) (hz : IsBoundedObservable Z) :
    cov F f (X-Y) Z = cov F f X Z - cov F f Y Z := by
  rw [cov,cov,cov,sub_mul,mean_sub (X := X*Z) (Y := Y*Z) hw (hx.mul hz) (hy.mul hz),mean_sub hw hx hy]
  ring

theorem cov_difference (hw : IsBoundedObservable (F.weight f))
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hz : IsBoundedObservable Z) (hh : IsBoundedObservable W) (c d : ℝ) :
    cov F f (X - c • Z) (Y - d • W) =
      (cov F f X Y - d * cov F f X W) - c * (cov F f Z Y - d * cov F f Z W) := by
  rw [cov_sub hw hx (hz.smul c) (hy.sub (hh.smul d)),cov_smul,
    cov_comm _ _ X, cov_comm _ _ Z, cov_sub hw hy (hh.smul d) hx,
    cov_sub hw hy (hh.smul d) hz,cov_smul,cov_smul,
    cov_comm _ _ Y X,cov_comm _ _ W X,cov_comm _ _ Y Z,cov_comm _ _ W Z]

variable {z : Site} {d C B E : ℝ}

theorem cov_error (hp : F.Pairing f z d d C)
    (hx : Paid (F.region 0 d) (F.site f) X B) (hy : Paid (F.region z d) (F.site f) Y B)
    (hz : Paid (F.region 0 d) (F.site f) (X-Z) E)
    (hh : Paid (F.region z d) (F.site f) (Y-W) E) :
    dist (cov F f X Y) (cov F f Z W) ≤ C * E * B + C * (E+B) * E := by
  have hw := Frame.covered_weight hp.smooth hp.compact
  have hu := hz.symm.apply hx
  have hv := hh.symm.apply hy
  have he : cov F f X Y - cov F f Z W = cov F f (X-Z) Y + cov F f Z (Y-W) := by
    rw [cov_sub hw hx.bounded hu.bounded hy.bounded, cov_comm _ _ Z (Y-W),
      cov_sub hw hy.bounded hv.bounded hu.bounded,cov_comm _ _ Y Z,cov_comm _ _ W Z]
    ring
  rw [Real.dist_eq,he]
  exact (abs_add_le _ _).trans (add_le_add (hp.cov hz hy) (hp.cov hu hh))

theorem shield_bounded (hρ : 0 < F.ρ) (hf : CompactSource f)
    (hx : IsBoundedObservable X) (k : Mixed.Symbol) (z : Site) (r : ℝ) :
    IsBoundedObservable (shield F X k z r f) := by
  have hg := hf.removed F r z
  exact ((Mixed.slot_bounded (ν := F.ν) (t := F.t) hx k).translate z).mul
    (Frame.covered_weight hρ ⟨hg.integrable.neg,hg.compact.neg⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
