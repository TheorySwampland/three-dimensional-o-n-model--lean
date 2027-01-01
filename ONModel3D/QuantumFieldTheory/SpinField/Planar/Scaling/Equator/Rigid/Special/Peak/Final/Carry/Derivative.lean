module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Derivative

/-! Differentiate the carried sensor response at an arbitrary
path time. Only the derivative at the distant cutoff remains
besides the Ward error and the true finite mixed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

def distant (F : Frame) (w : Window) (t s h : ℝ) (x : Point 2) (u : ℝ) (y : Point 2) :=
  deriv (fun r : ℝ =>
    let L := along t s h x u r
    let f := F.source (cut w.f) L
    Source.Insertion.cov F f (F.insert w.u 0 f L) (F.point y)) 0

def rim (F : Frame) (w : Window) (t s : ℝ) (x : Point 2) (u : ℝ) :=
  edge F (cut w.f) (lengthLog t s x u) (b t s x)

set_option maxHeartbeats 1200000 in
private theorem path_derivative
    {B D E M ε C : ℝ} {W : Point 2 → ℝ} {A : Observable}
    {L a : ℝ → Point 2 → ℝ} {c : Point 2}
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (he : IsBoundedObservable A)
    (hl : Length.Path L (fun u => generator c (L u)))
    (hd : Length.Path a (fun u => transport c (a u)))
    (hw : Variation.Estimate F w B D E M ε)
    (hdata : Variation.Data F B D E M W (L u) (a u))
    (hv : HasDerivAt (Cross.moment F w c W (L u) (a u)) v 0)
    (hi : ∀ r : ℝ, Cross.center F w.u A (F.source W (L u+r • a u)) =
        F.insert w.u 0 (F.source W (L u+r • a u)) (L u+r • a u))
    (hz : ∀ y, edge F W (L u) c y * cut w.u y = 0)
    (hc : ∀ y, edge F W (L u) c y ≠ 0 → |deriv (fun r : ℝ =>
        let f := F.source W (L u+r • a u)
        Source.Insertion.cov F f (F.insert w.u 0 f (L u+r • a u)) (F.point y)) 0| ≤ C)
    (ha : ∀ y, fderiv ℝ W y (speed c y) ≠ 0 → a u y = 0) :
    ∃ e, HasDerivAt (fun t => Cross.first F w.u A (F.source W (L t))
      (driveTest F (F.source W (L t)) (L t) (a t))) (v + e) u ∧
      |e| ≤ (∑ i, |c i|)*ε + (∫ y, |edge F W (L u) c y|)*C := by
  have hW := hdata.smooth.continuous
  have hK := hdata.compact
  have hl' := hdata.regular.optical.continuous
  have ha' := hdata.direction.continuous
  have hm : Continuous (generator c (L u)) :=
    hl.slope.comp ((continuous_const (y := u)).prodMk continuous_id)
  have hn : Continuous (transport c (a u)) :=
    hd.slope.comp ((continuous_const (y := u)).prodMk continuous_id)
  have hk := (Length.straight hl' ha').mixed (Length.straight hm hn) hν hW hK
  obtain ⟨h₃,h₄⟩ := edge_data hν hdata.smooth hK hl' c
  refine Cross.decomposed (b := c) (t := u) (C := C) hρ hA he (hl.curve hν hW hK)
    (hl.mixed hd hν hW hK) ((Length.straight hl' ha').curve hν hW hK) hk
    ?_ ?_ ?_ ?_ hw hdata hv h₃ h₄ hz ?_ (fun _ => rfl) hi ?_ ?_
  · simp only [zero_smul,add_zero]
  · simp only [zero_smul,add_zero]
  · simp only [zero_smul,add_zero]
  · simp only [zero_smul,add_zero]
    exact Length.swap ..
  · intro y hy
    unfold Cross.remote
    simp only [hi]
    exact hc y hy
  · intro r i
    exact integrable_special hν hdata.smooth hK (hdata.regular.optical.add
      ((contDiff_const (c := r)).smul hdata.direction)) i
  intro r y
  rw [← shifted (hdata.regular.optical.differentiable (by simp))
    (hdata.direction.differentiable (by simp))]
  rw [contract (L := L u + r • a u) hν (hdata.smooth.differentiable (by simp) y)
    ((hdata.regular.optical.add ((contDiff_const (c := r)).smul hdata.direction)).differentiable (by simp) y)]
  rw [fixed_edge ha]

theorem test_derivative
    {B D E M ε C : ℝ}
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hs : 0 < s) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖)
    (hw : Variation.Estimate F w B D E M ε)
    (hdata : Variation.Data F B D E M (cut w.f) (lengthLog t s x u) (Source.Lattice.direction t s h x u))
    (hz : ∀ y, rim F w t s x u y * cut w.u y = 0)
    (hc : ∀ y, rim F w t s x u y ≠ 0 → |distant F w t s h x u y| ≤ C)
    (ha : ∀ y, fderiv ℝ (cut w.f) y (speed (b t s x) y) ≠ 0 → Source.Lattice.direction t s h x u y = 0) :
    ∃ e, HasDerivAt (test F w t s h x) (rawMoment F w t s h x u + e) u ∧
      |e| ≤ (∑ i, |b t s x i|)*ε + (∫ y, |rim F w t s x u y|)*C := by
  exact path_derivative (L := lengthLog t s x) (a := Source.Lattice.direction t s h x)
    (c := b t s x) (u := u) (w := w) (W := cut w.f) (v := rawMoment F w t s h x u)
    (C := C) hν hρ hA (subtraction_bounded hρ w (shiftTime t s x))
    (length_path t hs hh hp) (direction_path t hs hh hp) hw hdata
    (raw_derivative hν hρ hA hf hs hh hp t u) (center_eq F w hs hh hp t u) hz hc ha

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
