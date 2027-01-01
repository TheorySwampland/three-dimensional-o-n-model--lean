module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Spatial.Weight

/-! Integrate the path first. The common spatial support
comes from the original spherical cutoff. The same identity
can therefore be used with any containing compact region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion
open Source.Lattice (Window direction outer)
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Spatial

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

open Source.Lattice (rawMoment ungated)

variable {n : ℝ} {K : Set (Point 2)}

def carried (F : Frame) (w : Window) (t s h : ℝ) (x : Point 2) :=
  ∫ u in (0:ℝ)..1, rawMoment F w t s h x u

def covers (K : Set (Point 2)) (n s : ℝ) :=
  ∀ x, Source.Cap.window n (atPoint s x) ≠ 0 → x ∈ K

theorem interchange (t : ℝ) (hs : 0 < s) (hk : IsCompact K) (he : covers K n s)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hn : 0 ≤ n) (hh : 0 < h) (hd : h ≤ exp (-n)) :
    IntegrableOn (fun x => outer t s n x 0 * carried F w t s h x) K ∧
    ungated F w t s n h = ∫ x in K, outer t s n x 0 * carried F w t s h x := by
  let f := fun u x => outer t s n x u * rawMoment F w t s h x u
  let S := Icc (0:ℝ) 1
  have hc : IsCompact (S ×ˢ K) := isCompact_Icc.prod hk
  let _ : CompactSpace (S ×ˢ K : Set (ℝ × Point 2)) := isCompact_iff_compactSpace.mp hc
  have hl : ContinuousOn (Function.uncurry f) (S ×ˢ K) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (active t hs continuous_subtypeVal.snd continuous_subtypeVal.fst
        (fun p => p.property.1.1) hν hρ hA hf hn hh hd)
  have hi : Integrable (Function.uncurry f) ((volume.restrict S).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hl.integrableOn_compact hc
  have hr (u : ℝ) : (∫ x, f u x) = ∫ x in K, f u x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have hz : Source.Cap.window n (atPoint s x) = 0 := by_contra fun hv => hx (he x hv)
    simp only [f,outer,hz,zero_mul]
  have hm (x : Point 2) : (∫ u in S, f u x) = outer t s n x 0 * carried F w t s h x := by
    rw [carried,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    exact congrArg (· * rawMoment F w t s h x u) (outer_fixed t n hs x hu.1)

  constructor
  · exact hi.swap.integral_prod_left.congr (.of_forall hm)
  change (∫ u in (0:ℝ)..1, ∫ x, f u x) = _
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  simp_rw [hr]
  rw [integral_integral_swap hi]
  exact setIntegral_congr_fun hk.measurableSet fun x _ => hm x

theorem tested_on (F : Frame) (w : Window) (t u h : ℝ) (he : covers K n s) :
    tested F w n t s h u = ∫ x in K, outer t s n x u * row F w t s h x u := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have hz : Source.Cap.window n (atPoint s x) = 0 := by_contra fun hv => hx (he x hv)
  simp only [outer,hz,zero_mul]

end Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
