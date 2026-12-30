module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CompactSlab

/-! A local box is a finite slab between the two sources.
Choose the motion step small relative to the reflection cost.
A fixed integer multiple of that step clears the entire box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open Wall.Separation (fieldMeasure Window)
open Wall.Separation.Patch (Dominates)
open Wall.Separation.Patch.Density.Retreat (AtSite Loaded Clearance compact_slab)
open Stress.Fixed.Shell.Slide (ratioCost)
open PhaseDiagram.Pressure (box_mem_iff)
open Detection.Positive.Axial (origin far)
open Recovery (location)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t w s δ : ℝ} {m : ℕ}

theorem local_slab (h : Realizes ν S p u Q) (hw : 0 < w)
    (ht : 16*w < t) (hs : outsideRadius w s < 3*w) :
    ∀ᶠ n in atTop, let r := ⌊2*t*u n⌋₊
      (localBox h t w s n).Finite ∧
      localBox h t w s n ⊆ Stress.Fixed.Shell.Slide.upper 2 (⌊t/2*u n⌋₊:ℤ) ∩ Stress.Fixed.Shell.Slide.lower 2 r ∧
      localBox h t w s n ⊆ Stress.Fixed.Shell.Slide.lower 0 r := by
  have hp : 0 < t := by linarith
  filter_upwards [face_small h hp hw hs,
    (size_limit h (by positivity : 0 ≤ 2*t)).eventually_const_le (show t+4*w < 2*t by linarith),
    (size_limit h (by positivity : 0 ≤ t/2)).eventually_le_const (show t/2 < t-4*w by linarith)]
    with n hn hh hl
  let a := Window.mesh h n
  let r := ⌊2*t*u n⌋₊
  let b := ⌊t/2*u n⌋₊
  have small (x : Site) (hx : x ∈ localBox h t w s n) :
      dist (location a x) (center t) ≤ 4*w := by
    rcases hx with hx|hx
    · exact (Metric.mem_closedBall.mp (hn hx)).trans (by linarith)
    exact le_of_lt (Metric.mem_ball.mp hx)
  have ht' (x : Site) (hx : x ∈ localBox h t w s n) : x ∈ box r := by
    apply (box_mem_iff _ _).mpr
    intro i
    have he := (dist_le_pi_dist (location a x) (center t) i).trans (small x hx)
    have hc : |center t i| ≤ t := by
      by_cases hi : i = 2
      · simp [center,hi,abs_of_pos hp]
      simp [center,hi,hp.le]
    rw [Real.dist_eq] at he
    have hz : |a.val * (x i:ℝ)| ≤ a.val * r :=
      (le_trans (b := t+4*w) (abs_le.mpr (by
        change |a.val * (x i:ℝ) - center t i| ≤ 4*w at he
        rw [abs_le] at he hc
        constructor <;> linarith only [hc.1,hc.2,he.1,he.2])) hh)
    rw [abs_mul,abs_of_pos a.property] at hz
    exact_mod_cast abs_le.mp (le_of_mul_le_mul_left hz a.property)
  refine ⟨(box r).finite_toSet.subset (fun x hx => ht' x hx),fun x hx =>
    ⟨?_,((box_mem_iff _ _).mp (ht' x hx) 2).2⟩,fun x hx =>
    ((box_mem_iff _ _).mp (ht' x hx) 0).2⟩
  have he := (dist_le_pi_dist (location a x) (center t) 2).trans (small x hx)
  rw [Real.dist_eq,center,Pi.single_eq_same,abs_le] at he
  have hz : a.val * b ≤ a.val * (x 2:ℝ) :=
    hl.trans (show t-4*w ≤ location a x 2 by linarith only [he.1])
  change (b:ℤ) ≤ x 2
  exact_mod_cast le_of_mul_le_mul_left hz a.property

def cost : ℕ := 32 + ratioCost * 2

theorem room (ht : 0 < t) : ∃ δ > (0:ℝ), δ ≤ 1 ∧ (cost:ℝ)*δ < t/2 := by
  let δ := min 1 (t/(4*(cost+1:ℝ)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hh := (le_div_iff₀ (by positivity : 0 < 4*(cost+1:ℝ))).mp
    (show δ ≤ t/(4*(cost+1:ℝ)) from min_le_right _ _)
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  linarith

theorem steps (h : Realizes ν S p u Q) (ht : 0 < t) (hm : 4*t < far m)
    (hδ : 0 < δ) (hc : (cost:ℝ)*δ < t/2) :
    ∃ q : ℕ, ∀ᶠ n in atTop,
      let r := ⌊δ*u n⌋₊
      let b := ⌊t/2*u n⌋₊
      let d := ⌊2*t*u n⌋₊
      cost*r ≤ b ∧ b ≤ d ∧ d ≤ 2^m*u n ∧ d + 32*r ≤ q*r := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((2*t + 32*δ)/δ)
  have hq' := (div_lt_iff₀ hδ).mp hq
  have hr := size_limit h hδ.le
  have hb := size_limit h (by positivity : 0 ≤ t/2)
  have hd := size_limit h (by positivity : 0 ≤ 2*t)
  refine ⟨q,?_⟩
  filter_upwards [(hr.const_mul (cost:ℝ)).eventually_lt hb hc,
    (hd.add (hr.const_mul 32)).eventually_lt (hr.const_mul (q:ℝ)) hq'] with n hn hj
  let a := Window.mesh h n
  let r := ⌊δ*u n⌋₊
  let b := ⌊t/2*u n⌋₊
  let d := ⌊2*t*u n⌋₊
  have hl : a.val * ((cost:ℝ)*r) ≤ a.val * b := by rw [mul_left_comm]; exact hn.le
  have hh : a.val * ((d:ℝ)+32*r) ≤ a.val * ((q:ℝ)*r) := by
    rw [mul_add,mul_left_comm a.val 32,mul_left_comm a.val (q:ℝ)]
    exact hj.le
  refine ⟨?_,Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),
    ?_,?_⟩
  · exact_mod_cast le_of_mul_le_mul_left hl a.property
  · rw [far,pow_succ] at hm
    refine Nat.le_of_lt ((Nat.floor_lt (by positivity)).mpr ?_)
    push_cast
    exact mul_lt_mul_of_pos_right (by linarith) (by exact_mod_cast h.pos n)
  exact_mod_cast le_of_mul_le_mul_left hh a.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
