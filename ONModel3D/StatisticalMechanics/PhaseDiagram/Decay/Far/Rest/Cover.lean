module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Profile
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Every bounded inner window is dominated by an average of translates of one smooth
source, so its defect against a nonnegative outer window is controlled by the defects of the
translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Finset MeasureTheory
open Duration (Window windowed two)
open Ratio (defect box_mono)
open Ratio.Far (seed seed_nonneg seed_support sum_seed seed_apply)
open Ratio.Trace (slide slide_apply)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The average of the translates of the source over a box. -/
def cover (r A : ℕ) (H : ℝ) : Window := ∑ y ∈ box A, H • slide y (seed r)

theorem sub_mem_box {x y : Site} {r s : ℕ} (hx : x ∈ box r) (hy : y ∈ box s) : x - y ∈ box (r + s) := by
  rw [Radial.mem_box_iff] at *
  have h := Radial.rad_add_le x (-y)
  rw [Radial.rad_neg, ← sub_eq_add_neg] at h
  omega

/-- The average is constant well inside its box. -/
theorem cover_apply (r A L : ℕ) (H : ℝ) (hA : L + r ≤ A) {x : Site} (hx : x ∈ box L) :
    cover r A H x = H := by
  have h1 : cover r A H x = ∑ y ∈ box A, H * seed r (x - y) := by
    rw [cover, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [Finsupp.smul_apply, slide_apply, smul_eq_mul]
  have h2 : ∑ y ∈ box A, seed r (x - y) = ∑ z ∈ box r, seed r z := by
    symm
    refine sum_bij_ne_zero (fun z _ _ => x - z) (fun z hz _ => ?_) (fun a _ _ b _ _ hab => ?_)
      (fun y _ hne => ⟨x - y, ?_, ?_, by abel⟩) fun z _ _ => by rw [sub_sub_cancel]
    · exact box_mono hA (sub_mem_box hx hz)
    · simpa using hab
    · exact seed_support r (Finsupp.mem_support_iff.mpr hne)
    · exact hne
  rw [h1, ← mul_sum, h2, sum_seed le_rfl, mul_one]

theorem cover_nonneg (r A : ℕ) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ cover r A H := by
  refine sum_nonneg fun y _ => ?_
  intro x
  rw [Finsupp.smul_apply, slide_apply, smul_eq_mul]
  exact mul_nonneg hH (seed_nonneg r _)

/-- The defect of a nonnegative bounded window. -/
theorem defect_bounded (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {w f : Window} (hw : 0 ≤ w)
    (hf : 0 ≤ f) {r A L : ℕ} (hA : L + r ≤ A) (hs : f.support ⊆ box L) {H K : ℝ} (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hfH : ∀ x, f x ≤ H)
    (hq : ∀ y ∈ box A, defect i j ν (slide y (seed r)) w w ≤ K) :
    defect i j ν f w w ≤ (H * (2 * A + 1) ^ 3) ^ 2 * K := by
  have hle : f ≤ cover r A H := fun x => by
    by_cases hx : x ∈ box L
    · rw [cover_apply r A L H hA hx]; exact hfH x
    · rw [Finsupp.notMem_support_iff.mp fun h => hx (hs h)]
      exact cover_nonneg r A hH x
  rw [defect_swap]
  refine (defect_mono h hij w hf hle).trans ?_
  rw [← defect_swap]
  refine (defect_combination h hij hw (box A) (fun _ => H) (fun y => slide y (seed r)) hK hq).trans_eq ?_
  rw [sum_const, Pressure.box_card, abs_of_nonneg hH, nsmul_eq_mul]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
