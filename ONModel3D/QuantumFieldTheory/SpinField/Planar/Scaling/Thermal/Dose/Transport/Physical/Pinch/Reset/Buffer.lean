module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Area.Digit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For a sufficiently small hole, the fixed buffer screens its exterior. The angular
estimate on a thin column is applied before taking the limit in the number of digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (samplePoint)
open Equator.Rigid.Special.Axis.Purity.Insert (portion portion_fit)
open Equator.Arm.Opening (Guard.Column)
open Equator.Plane (data layer sample block)
open Equator.Prior.Square (shannon)
open Planar.Recovery.Plane.Hole.Area (digits_limit)
open scoped Classical

/-- The information between the hole and the unseen exterior given the buffer. -/
def price (Y B : Patch) (p : Index) : ℝ :=
  cmi (shannon (data (sample p.2.1))) (Y.bits p) ((Y.remove B).bits p)
    (Patch.total p \ (Y.bits p ∪ (Y.remove B).bits p))

private theorem sampled {t : ℕ → ℝ} {i n : ℕ} {r : ℝ} {x : Sweep.Site} :
    x ∈ portion t (Metric.ball 0 r) i n ↔ x ∈ layer n ∧
      ‖Sweep.position (1,0) x‖ < r * Real.exp (t i) := by
  have h : Sweep.position (1,0) x = Sweep.embed x := by simp [Sweep.position]
  rw [portion, Finset.mem_filter, mem_ball_zero_iff, samplePoint, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), h, mul_comm]

theorem portion_mono (t : ℕ → ℝ) {s r : ℝ} (h : s ≤ r) (i n : ℕ) :
    portion t (Metric.ball 0 s) i n ⊆ portion t (Metric.ball 0 r) i n := by
  intro x hx
  exact sampled.mpr ⟨(sampled.mp hx).1,(sampled.mp hx).2.trans_le
    (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)⟩

/-- The outer radius is arbitrary and the inner one is chosen uniformly along the mesh. -/
theorem screen_price {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Filter ℕ} {t : ℕ → ℝ} (ht : Tendsto t U atTop) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ s, 0 < s ∧ s ≤ r ∧ ∀ᶠ p in Equator.Loop.Time.Light.mesh U,
      price (portion t (Metric.ball 0 s)) (portion t (Metric.ball 0 r)) p ≤ ε := by
  obtain ⟨w,hw,hw',h⟩ := Equator.Arm.Opening.Guard.classical hν
    (Equator.Arm.Opening.Guard.slit hν (Equator.Arm.Opening.Guard.dense hν)) one_pos (half_pos hε)
  let s := w * (r / 4)
  have hs : s ≤ r / 4 := mul_le_of_le_one_left (by positivity) hw'
  have hs' : s ≤ r := hs.trans (by linarith)
  have hl : Tendsto (fun i => r / 4 * Real.exp (t i)) U atTop :=
    (Real.tendsto_exp_atTop.comp ht).const_mul_atTop (by positivity)
  have hω : (0:ℂ) ∈ Sweep.cell := by rw [Sweep.mem_cell]; norm_num [Set.mem_Ico]
  refine ⟨s,by unfold s; positivity,hs',eventually_mesh.mpr ?_⟩
  filter_upwards [hl.eventually h] with i hi
  filter_upwards [hi (1,0) hω] with n hn
  let Y := portion t (Metric.ball 0 s) i n
  let B := portion t (Metric.ball 0 r) i n
  let Z := B \ Y
  have hb : B ⊆ layer n := Finset.filter_subset _ _
  have hy : Y ⊆ layer n := Finset.filter_subset _ _
  have hz : Z ⊆ layer n := Finset.sdiff_subset.trans hb
  have hu : Z ∪ Y = B := Finset.sdiff_union_of_subset (portion_mono t hs' i n)
  have he := hn Z Y hz (fun _ hx => Finset.mem_sdiff.mpr
    ⟨hy hx,fun hz' => (Finset.mem_sdiff.mp hz').2 hx⟩) (fun x hx => ?_) (fun x hx y hy' hxy => ?_)
  · rw [Finset.union_comm Z Y] at he
    exact (digits_limit hy hz disjoint_sdiff_self_right).eventually_le_const
      (he.trans_lt (half_lt_self hε))
  · have hx' := (sampled.mp hx).2
    have hx₁ : ‖Sweep.position (1,0) x‖ ≤ w * (r / 4 * Real.exp (t i)) := by
      rw [← mul_assoc]
      exact hx'.le
    refine ⟨(Complex.abs_re_le_norm _).trans hx₁,(Complex.abs_im_le_norm _).trans ?_⟩
    exact hx₁.trans (mul_le_mul_of_nonneg_right (by linarith : w ≤ 2) (by positivity))
  · rw [hu]
    refine sampled.mpr ⟨hx,?_⟩
    have h₁ := (sampled.mp hy').2.trans_le (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
    have h₂ := norm_le_norm_add_norm_sub' (Sweep.position (1,0) x) (Sweep.position (1,0) y)
    linarith [mul_pos hr (Real.exp_pos (t i))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch
end
