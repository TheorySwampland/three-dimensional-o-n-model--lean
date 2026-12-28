module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Clock

/-! Invariance of the physical one-point orbit gives invariance of
every dyadic ground test, even when the two frames differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter
open scoped Topology
open Selection.Threshold (Fiber)
open Mixing (spin spin_near)
open Delete.Exterior (PointField planeSignal)
open Axial (far)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
  {C : ℕ → Frame P l} {K : Family N Axial.width} {χ : P.Charge}
  {A : Frame P l} {ξ : ℝ → P.E}

theorem point_fixed (hn : Tendsto N l atTop) (hg : Grounded C χ K)
    (hk : PointField A ξ (P.bottom χ) K)
    (hi : ∀ t > (0:ℝ), Tendsto (fun i => dist (spin (A.lift i (ξ t))) (A.lift i (ξ t)))
      l (𝓝 0)) (m : ℕ) : Fixed (C m) χ := by
  let p (i : ι) := 2^m * N i
  let a := far m ^ P.bottom χ
  let v (i : ι) := a • A.lift i (ξ ((2:ℝ)^m))
  have hp : Tendsto (fun i => (p i : ℝ) / N i) l (𝓝 ((2:ℝ)^m)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i h
    rw [show p i = 2^m * N i from rfl,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (by positivity)]
  have hs : Tendsto (fun z : ℕ × ι => dist (signal (P.bottom χ) K m z) (v z.2))
      (atTop.curry l) (𝓝 0) := by
    have h := (hk _ (by positivity) p hp).const_mul ‖a‖
    rw [mul_zero] at h
    refine h.congr fun z => ?_
    rw [← dist_smul₀,signal,weight_eq,mul_smul]
    rfl
  have hc : Tendsto (fun i => dist ((C m).test χ i) (v i)) l (𝓝 0) := by
    have h := (hg m).add hs
    rw [add_zero] at h
    have he : Tendsto (fun z : ℕ × ι => dist ((C m).test χ z.2) (v z.2))
        (atTop.curry l) (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun _ => ?_) h
      exact (dist_triangle _ _ _).trans (add_le_add (dist_comm _ _).le le_rfl)
    intro s hs
    exact (eventually_curry_iff.mp (he hs)).exists.choose_spec
  have hv : Tendsto (fun i => dist (spin (v i)) (v i)) l (𝓝 0) := by
    have h := (hi ((2:ℝ)^m) (by positivity)).const_mul ‖a‖
    rw [mul_zero] at h
    simpa only [v,map_smul,dist_smul₀] using h
  have ht := (spin_near hc hv).add hc
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => ?_) ht
  exact (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_comm _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
