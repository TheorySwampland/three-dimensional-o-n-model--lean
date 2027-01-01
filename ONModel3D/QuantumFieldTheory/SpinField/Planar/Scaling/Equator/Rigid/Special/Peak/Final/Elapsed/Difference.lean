module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Elapsed.Interval

/-! Exact endpoint identity for the shift on the same
physical chart and with the same annulus at both times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Elapsed

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}
variable {n m : ℝ} {K : Set (Point 2)}
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]

open Seam (P k B)

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f)

include hν hρ hA hw

set_option maxHeartbeats 1000000 in
theorem difference_eq (hs : 0 < s) (n : ℝ) :
    B F w n 1 s - B F w n 0 s =
      ∫ t in (0:ℝ)..1, ∫ x, mask n s x * difference F w t s x := by
  obtain ⟨K,hK,h⟩ := compact n hs
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he := h s le_rfl
  let S := Icc (0:ℝ) 1
  have hS : IsCompact S := isCompact_Icc
  let _ : CompactSpace (S ×ˢ K : Set (ℝ × Point 2)) :=
    isCompact_iff_compactSpace.mp (hS.prod hK)
  let f (t : ℝ) (x : Point 2) := mask n s x * difference F w t s x
  have hc : ContinuousOn (Function.uncurry f) (S ×ˢ K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have ht : Continuous (fun a : (S ×ˢ K : Set (ℝ × Point 2)) => a.val.1) :=
      continuous_subtypeVal.fst
    have hx : Continuous (fun a : (S ×ˢ K : Set (ℝ × Point 2)) => a.val.2) :=
      continuous_subtypeVal.snd
    exact (continuous_mask n (continuous_const (y := s)) hx).mul
      (continuous_difference hν hρ hA hw ht continuous_const hx (fun _ => hs.le))
  have hi : Integrable (Function.uncurry f) ((volume.restrict S).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (hS.prod hK)
  have hu (t : ℝ) : IntegrableOn (fun x => mask n s x*inner F w t s x) K := by
    refine ContinuousOn.integrableOn_compact hK ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have hx : Continuous (fun a : K => a.val) := continuous_subtypeVal
    exact (continuous_mask n (continuous_const (y := s)) hx).mul
      (continuous_inner hν hρ hA hw (continuous_const (y := t)) continuous_const hx (fun _ => hs.le))
  change (∫ x, mask n s x*inner F w 1 s x) - (∫ x, mask n s x*inner F w 0 s x) = _
  rw [restrict he,restrict he,← integral_sub (hu 1) (hu 0),
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  simp_rw [fun t => restrict he (difference F w t s)]
  rw [integral_integral_swap hi]
  exact setIntegral_congr_fun hK.measurableSet fun x _ => unit hν hρ hA hw hs.le n x

end Elapsed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
