module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Clip

/-! Choose the physical bump and clip it just once. On either sequence
the two prediction costs add on the same conditioning shell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Filter NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)

variable {ν : Bond.State} {S : LatticeFamily} {p f : RealTest}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}
    {a b ε : ℝ} {F : Bond.Test}

private theorem combine (hS : IsRawField S) (hf : IsUnitBumpAt f 0 b) (c : Fin 2)
    (hw : ∀ᶠ i in atTop, prediction (spin ν S p (u i) (hu i) c -
      window ν S p (u i) (hu i) f c) ⌊a*(u i:ℝ)⌋₊ ≤ ε/2)
    (hc : Approx ν hS p u hu a (fun i => window ν S p (u i) (hu i) f c) (ε/2) F) :
    Approx ν hS p u hu a (fun i => spin ν S p (u i) (hu i) c) ε F := by
  filter_upwards [hw,hc] with i hi hj
  refine ⟨hj.1,?_⟩
  have hz : IsBoundedObservable (window ν S p (u i) (hu i) f c) := by
    rw [window_eq hS hf (hu i) c]
    exact .finsetSum _ (fun x => ((coordinate_bounded x c).smul _).smul _) _
  have he := prediction_add_le ((bounded_spin ν S p (hu i) c).sub hz)
    (hz.sub hj.1.1) ⌊a*(u i:ℝ)⌋₊
  rw [sub_add_sub_cancel] at he
  exact he.trans ((add_le_add hi hj.2).trans_eq (add_halves ε))

theorem spins (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Current.BoundedTwist) (hu' : StrictMono u) (hv' : StrictMono v)
    (hc : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q)
    (hd : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) Q) :
    Spins ν hS p u hu v hv := by
  intro a ha ε hε c
  obtain ⟨b,hb,hb',hw⟩ := small_window hν hS hp ht ha hε
  let f := unitBumpTest 0 b hb
  have hf : IsUnitBumpAt f 0 b := isUnitBumpAt_unitBumpTest _ _ _
  have hg : ∀ x, a/2 ≤ ‖x‖ → componentTest (N := 2) c f x = 0 := by
    intro x hx
    have he : f x = 0 := by
      by_contra hn
      have hs := Metric.mem_closedBall.mp (hf.support hn)
      rw [dist_zero_right] at hs
      exact hb'.not_ge (hx.trans hs)
    exact (componentTest_apply (N := 2) c f x).trans (by rw [he, zero_smul])
  obtain ⟨F,h₁,h₂⟩ := common_clip hν hS hp hu' hv' hc hd ha (componentTest c f) hg (half_pos hε)
  exact ⟨F, combine hS hf c (hw f hf u hu' hu c) h₁, combine hS hf c (hw f hf v hv' hv c) h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
