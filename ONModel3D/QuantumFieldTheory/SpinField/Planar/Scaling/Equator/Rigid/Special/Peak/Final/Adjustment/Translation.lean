module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Adjustment.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Segment
import Mathlib.Tactic.Positivity

/-! The total change of the carried scalar test under a
translation of its cutoff is controlled by the remote derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Source.Lattice (Window)
open Equator.Quiet.Profile (codim gain)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero cut_one cut_compact)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Adjustment

variable {F : Frame} {A : Observable} {u : ℝ} {c : Point 2} {W L a : Point 2 → ℝ} {w : Window}

theorem translation (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hB : IsBoundedObservable A)
    (hw : 0 < w.f) (hL : Continuous L) (ha : Continuous a)
    {C K : ℝ}
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, F.source (slope w c t) L y ≠ 0 →
      cut w.u y = 0 ∧ a y = 0 ∧ |effect F w.u A (mask w c t) L a y| ≤ C)
    (hk : ∀ t ∈ Icc (0:ℝ) 1, (∫ y, |F.source (slope w c t) L y|)*C ≤ K) :
    |probe F w.u A (Single.window w c) L a - probe F w.u A (cut w.f) L a| ≤ K := by
  have ht := mask_curve hw c
  have h (t : ℝ) (h₁ : t ∈ Icc (0:ℝ) 1) :
      ∃ e, HasDerivAt (fun r => probe F w.u A (mask w c r) L a) ((0:ℝ)+e) t ∧ |e| ≤ K := by
    obtain ⟨v,hv,he⟩ := exterior hν hρ hA hB ht hL ha
      (t := t) (u := w.u) (C := C)
      (fun y => mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hy => (hz t h₁ y hy).1))
      (fun y hy => (hz t h₁ y hy).2.1)
      (fun y hy => (hz t h₁ y hy).2.2)
    exact ⟨v,by rwa [zero_add],he.trans (hk t h₁)⟩
  have hi := Carry.integrate_error (g := fun _ => 0) continuousOn_const h
  have he : mask w c 0 = cut w.f := by
    funext y
    simp only [mask,Single.window,offset,smoothTransition.zero,zero_smul,add_zero]
  have hf : mask w c 1 = Single.window w c := by
    simp only [mask,offset,smoothTransition.one,one_smul]
  simpa only [he,hf,intervalIntegral.integral_zero,sub_zero] using hi

end Adjustment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
