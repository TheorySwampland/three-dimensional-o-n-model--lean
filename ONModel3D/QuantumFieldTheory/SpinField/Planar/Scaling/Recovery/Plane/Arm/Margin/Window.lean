module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Window.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose

/-! A bounded physical truncation screens the aligned open unit disc in the finite digit laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Critical (Spacing)
open Scaling.Equator Scaling.Equator.Arm.Opening
open Scaling.Equator.Contact.Outer (sites planePosition_eq)
open Scaling.Equator.Contact.Outer.Multiply (alignedPose alignedPose_cell)
open Scaling.Equator.Plane (layer place sample data block)
open Scaling.Equator.Prior (flat)
open Scaling.Equator.Prior.Square (shannon)
open Scaling.Recovery.Plane.Arm.Exhaust (mem_aligned)
open Recovery.Plane.Contact (planePosition)
open scoped Topology

private theorem aligned_norm (t : ℕ → ℝ) {a : ℕ → Spacing}
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (i : ℕ) (u : Sweep.Site) :
    ‖planePosition (a i) u‖ = (Real.exp (t i))⁻¹ * ‖Sweep.position (alignedPose i) u‖ := by
  rw [planePosition_eq, he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.exp_pos _).le)]
  simp [alignedPose, Sweep.position]

private theorem position_le_place (i : ℕ) (u : Sweep.Site) :
    ‖Sweep.position (alignedPose i) u‖ ≤ 2 * ‖place u‖ := by
  have h₁ := Guard.coordinate_le (place u) 0 1
  have h₂ := Guard.coordinate_le (place u) 0 2
  simp [place] at h₁ h₂
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hpos : Sweep.position (alignedPose i) u = Sweep.embed u := by
    simp [alignedPose, Sweep.position]
  rw [hpos, Sweep.embed_re, Sweep.embed_im, two_mul]
  exact add_le_add h₁ h₂

theorem window {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {a : ℕ → Spacing}
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ → ℕ) (D : Set ℂ), Bornology.IsBounded D ∧ ∀ᶠ i in atTop,
      let P := sites t alignedPose (Metric.ball (0 : ℂ) 1) i
      P ⊆ layer (M i) ∧
        (∀ u ∈ layer (M i), planePosition (a i) u ∈ D) ∧
        ∀ᶠ n in atTop, layer (M i) ⊆ layer n ∧ ∀ᶠ k in atTop,
          cmi (shannon (data (sample n))) (block k P) (block k (layer (M i) \ P))
            (block k (layer n \ layer (M i))) ≤ ε := by
  obtain ⟨w, hw, _, hGuard⟩ :=
    Guard.classical hν (Guard.slit hν (Guard.dense hν)) (s := 1) one_pos (half_pos hε)
  let C : ℝ := w⁻¹ + 1
  have hC : 0 < C := add_pos (inv_pos.mpr hw) one_pos
  have hwC : 1 ≤ w * C := by
    rw [show C = w⁻¹ + 1 from rfl, mul_add, mul_inv_cancel₀ hw.ne', mul_one]
    linarith only [hw]
  let N (i : ℕ) := Real.exp (t i)
  let R (i : ℕ) := C * N i
  let M (i : ℕ) := ⌈(C + 2) * N i⌉₊
  let D := Metric.closedBall (0 : ℂ) (2 * (C + 3))
  let Y := Metric.ball (0 : ℂ) 1
  have hY : Sweep.Window Y := ⟨Metric.isOpen_ball.measurableSet, Metric.isBounded_ball⟩
  have hNlim : Tendsto N atTop atTop := Real.tendsto_exp_atTop.comp ht
  have hRlim : Tendsto R atTop atTop := hNlim.const_mul_atTop hC
  refine ⟨M, D, Metric.isBounded_closedBall, ?_⟩
  filter_upwards [hRlim.eventually hGuard, hNlim.eventually_ge_atTop (2 : ℝ)] with i hi hNi
  let P := sites t alignedPose Y i
  have hNp : 0 < N i := Real.exp_pos _
  have hRp : 0 < R i := mul_pos hC hNp
  have hUnit (u : Sweep.Site) (hu : u ∈ P) : ‖Sweep.position (alignedPose i) u‖ ≤ N i := by
    have h := (mem_aligned he hY i u).mp hu
    rw [Metric.mem_ball, dist_zero_right, aligned_norm t he, inv_mul_eq_div] at h
    exact ((div_lt_iff₀ hNp).mp h).le.trans_eq (one_mul _)
  have hCol (u : Sweep.Site) (hu : u ∈ P) : Sweep.position (alignedPose i) u ∈ Guard.Column w (R i) := by
    have h₁ := mul_le_mul_of_nonneg_right hwC hNp.le
    have h₂ : N i ≤ 2 * R i := by
      have hC₁ : 1 ≤ C := by
        unfold C
        linarith only [inv_pos.mpr hw]
      have h := mul_le_mul_of_nonneg_right hC₁ hNp.le
      unfold R
      linarith only [h, hNp]
    refine ⟨(Complex.abs_re_le_norm _).trans ((hUnit u hu).trans ?_),
      (Complex.abs_im_le_norm _).trans ((hUnit u hu).trans h₂)⟩
    simpa only [one_mul, R, mul_assoc] using h₁
  have hNear (u v : Sweep.Site) (hv : v ∈ P)
      (huv : ‖Sweep.position (alignedPose i) u - Sweep.position (alignedPose i) v‖ ≤ 1 * R i) :
      u ∈ layer (M i) := by
    have hpos : ‖Sweep.position (alignedPose i) u‖ ≤ R i + N i := by
      linarith only [hUnit v hv, huv, norm_le_norm_sub_add
        (Sweep.position (alignedPose i) u) (Sweep.position (alignedPose i) v)]
    have hBox := Guard.bounded (alignedPose_cell i) (x := place u) rfl
      (by simpa only [Guard.spot_place] using hpos)
    have hM : (C + 2) * N i ≤ (M i : ℝ) := Nat.le_ceil _
    apply Guard.place_box.mp (Guard.mem_box.mpr _)
    dsimp only [R] at hBox
    linarith only [hBox, hM, hNi]
  have hP : P ⊆ layer (M i) := fun u hu => hNear u u hu (by simpa using hRp.le)
  have hD (u : Sweep.Site) (hu : u ∈ layer (M i)) : planePosition (a i) u ∈ D := by
    have hM : (M i : ℝ) < (C + 2) * N i + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by positivity) hNp.le)
    have hPlace := Guard.mem_box.mp (Guard.place_box.mpr hu)
    have hBound := position_le_place i u
    rw [Metric.mem_closedBall, dist_zero_right, aligned_norm t he, inv_mul_eq_div]
    exact (div_le_iff₀ hNp).mpr (by linarith only [hM, hPlace, hBound, hNi])
  refine ⟨hP, hD, ?_⟩
  filter_upwards [hi (alignedPose i) (alignedPose_cell i), Plane.Limit.eventually_layer (layer (M i))]
    with n hn hMn
  refine ⟨hMn, ?_⟩
  let J := layer (M i) \ P
  let Z := layer n \ layer (M i)
  have hu : J ∪ P = layer (M i) := sdiff_union_of_subset hP
  have hJ : J ⊆ layer n := sdiff_subset.trans hMn
  have hX : P ⊆ layer n \ J := fun u hu' =>
    mem_sdiff.mpr ⟨hMn (hP hu'), fun hJ' => (mem_sdiff.mp hJ').2 hu'⟩
  have hAngle : Prior.cmi (sample n) (flat J) (flat P) (flat Z) ≤ ε / 2 := by
    simpa only [hu] using hn J P hJ hX hCol (fun u _ v hv huv => by rw [hu]; exact hNear u v hv huv)
  have hd : Disjoint J P := sdiff_disjoint
  have hdZ : Disjoint (J ∪ P) Z := by rw [hu]; exact sdiff_disjoint.symm
  have hs : J ∪ P ∪ Z ⊆ layer n := by
    rw [hu, union_comm]
    exact (sdiff_union_of_subset hMn).subset
  have hLimit := Prior.Square.information_limit (ν := sample n) hd hdZ
    (fun A hA => Prior.Square.sample_fine (Prior.Square.flat_box (hA.trans hs)))
  filter_upwards [hLimit.eventually_lt_const (hAngle.trans_lt (half_lt_self hε))] with k hk
  change cmi (shannon _) (block k P) (block k J) (block k Z) ≤ ε
  unfold cmi
  rw [union_comm (block k P) (block k J), ← Plane.block_union, ← Plane.block_union, ← Plane.block_union]
  exact (sub_right_comm _ _ _).trans_le hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
end
