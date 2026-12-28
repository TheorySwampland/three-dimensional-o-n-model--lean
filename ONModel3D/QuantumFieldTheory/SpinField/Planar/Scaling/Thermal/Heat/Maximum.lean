module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Locus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.ConfigLimit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Each nonempty local class has a largest absolute response. One
actual magnetic configuration thus controls all configurations in the
quadratic integral, including all the replacement packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter Set NonGaussian
open Critical.Interaction (radius)
open Reheat (profile)
open QFTInfra.Foundation (Config)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t s : ℝ} {T : ℕ → ℝ} {P Q : FieldLaw 2} {N n : ℕ}

namespace Arrangement

def functional (P : FieldLaw 2) (Δ : ℝ) (z : Coordinates n) : ℝ :=
  (∏ i, Sign.tail z.2 i ^ Δ) *
    (Sign.product P (Sign.neutral n) z.1 / profile P (radius (z.1 0 - z.1 1)) -
      Sign.cosine P (Sign.neutral n) (Sign.tail z.1))

theorem local_eq (P : FieldLaw 2) (Δ : ℝ) (N : ℕ) (hs : 0 < s) :
    localClass P Δ N s =
      ⋃ n : Fin (N+1), functional P Δ '' locus N n.val s := by
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    refine mem_iUnion.mpr ⟨⟨a.pairs,Nat.lt_succ_of_le a.size⟩,⟨a.x,a.d⟩,?_,rfl⟩
    exact ⟨fun i => ⟨a.cutoff i,(a.factors.interval i).2⟩,a.factors.lower,a.left,a.right,
      a.localBall,a.first,a.second,a.gap⟩
  · intro hy
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
    change Valid N s z at hz
    exact ⟨⟨i.val,Nat.le_of_lt_succ i.isLt,z.1,z.2,hz.distances hs,hz.left,hz.right,
      hz.localBall,fun j => (hz.bounds j).1,hz.first,hz.second,hz.gap⟩,rfl⟩

theorem functional_continuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hg : Relative (profile P)) (hs : 0 < s) (Δ : ℝ) :
    ContinuousOn (functional P Δ) (locus N n s) := by
  intro z hz
  change Valid N s z at hz
  have hi := (hz.distances hs).injective
  have hm : ContinuousAt (fun y : Coordinates n => ∏ i, Sign.tail y.2 i ^ Δ) z := by
    apply tendsto_finsetProd
    intro i _
    have hd : Continuous (fun y : Coordinates n => Sign.tail y.2 i) :=
      (continuous_apply i.succ.succ).comp continuous_snd
    exact ((hd.tendsto _).rpow_const (.inl ((hz.distances hs).interval i.succ.succ).1.ne'))
  have ha : ContinuousAt (fun y : Coordinates n =>
      Sign.product P (Sign.neutral n) y.1) z :=
    (Sign.product_continuousAt hν hS hp h hT ht _ hi).comp continuous_fst.continuousAt
  have hb : ContinuousAt (fun y : Coordinates n =>
      Sign.cosine P (Sign.neutral n) (Sign.tail y.1)) z :=
    (Sign.cosine_continuousAt hν hS hp h hT ht _ (Sign.distances_tail
      (hz.distances hs)).injective).comp
      (f := fun y : Coordinates n => Sign.tail y.1)
      (continuous_pi fun i => (continuous_apply i.succ.succ).comp continuous_fst).continuousAt
  have hd : 0 < radius (z.1 0 - z.1 1) :=
    (div_pos hs (by positivity : 0 < (N:ℝ)+1)).trans_le hz.gap.1
  have hr : Continuous (fun y : Coordinates n => radius (y.1 0 - y.1 1)) :=
    radius_continuous.comp (((continuous_apply 0).comp continuous_fst).sub
      ((continuous_apply 1).comp continuous_fst))
  have hc := (Reheat.profile_continuousAt hν hS hp h hT ht hd).comp
    (x := z) (f := fun y : Coordinates n => radius (y.1 0 - y.1 1)) hr.continuousAt
  exact (hm.mul ((ha.div hc (hg.positive _ hd).ne').sub hb)).continuousWithinAt

end Arrangement

theorem compact_localClass (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hg : Relative (profile P)) (hs : 0 < s) (Δ : ℝ) (N : ℕ) :
    IsCompact (localClass P Δ N s) := by
  rw [Arrangement.local_eq P Δ N hs]
  exact isCompact_iUnion fun i => (Arrangement.compact N i.val s).image_of_continuousOn
    (Arrangement.functional_continuous hν hS hp h hT ht hg hs Δ)

theorem maximum_localClass (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hg : Relative (profile P)) (hs : 0 < s) (Δ : ℝ)
    (hn : Nonempty (Arrangement N s)) :
    ∃ w ∈ localClass P Δ N s, ∀ a : Arrangement N s, |a.response P Δ| ≤ |w| := by
  obtain ⟨a⟩ := hn
  obtain ⟨w,hw,hw'⟩ := (compact_localClass hν hS hp h hT ht hg hs Δ N).exists_isMaxOn
    ⟨_,a,rfl⟩ (show Continuous (fun x : ℝ => |x|) from continuous_id.abs).continuousOn
  exact ⟨w,hw,fun b => hw' ⟨b,rfl⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
