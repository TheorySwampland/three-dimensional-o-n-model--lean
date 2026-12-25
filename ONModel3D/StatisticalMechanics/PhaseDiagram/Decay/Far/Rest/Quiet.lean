module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Square

/-! The defects of the Laplace windows at the two ends of a still interval, for the smooth
source at its beginning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (Window windowed two unit)
open Combine (IsShell)
open Ratio (defect defectForm defectForm_apply wave IsSource)
open Ratio.Far (seed level isSource_seed)
open Ratio.Trace (slide slide_apply slide_nonneg)
open Tensor (point)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The parallelogram bound of the positive form. -/
theorem defect_add_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p : Window} (hp : 0 ≤ p)
    (f g : Window) : defect i j ν p (f + g) (f + g) ≤
      2 * defect i j ν p f f + 2 * defect i j ν p g g := by
  have h1 := positive h hij p (f - g) hp
  have he : defectForm i j ν p (f + g) (f + g) + defectForm i j ν p (f - g) (f - g) =
      2 * defectForm i j ν p f f + 2 * defectForm i j ν p g g := by
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    ring
  simp only [defectForm_apply] at he
  linarith

/-- The smooth source has a small defect against the Laplace window at its scale. -/
theorem seed_defect (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop,
      defect i j ν (seed (2 ^ m / 1000)) (wave m) (wave m) ≤ ε := by
  obtain ⟨⟨A, hA, ha⟩, hn, hw, -⟩ := Frame.frame hN h hij hq
  set v := A * (Radial.mass / 2)
  set e := min 1 (ε / (2 * (2 * |v| + 2)))
  have he : 0 < e := by positivity
  filter_upwards [Ratio.Far.two_limit h hij hn hA ha he,
    Ratio.Far.square_limit h hij hn hw hA ha (half_pos hε)] with m h1 h2
  have h3 := abs_le.mp (h1 m le_rfl)
  have h4 := abs_le.mp h2
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e * (2 * (2 * |v| + 2)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  rw [defect]
  set V := two i j ν (seed (2 ^ m / 1000)) (wave m)
  have h5 : V * V - v ^ 2 ≤ ε / 2 := by
    have h6 : V * V - v ^ 2 = (V - v) * (V + v) := by ring
    rw [h6]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h7 : |V + v| ≤ 2 * |v| + 1 := by
      have := abs_add_le (V - v) (2 * v)
      rw [show V - v + 2 * v = V + v by ring, abs_mul, abs_two] at this
      linarith [h1 m le_rfl]
    calc _ ≤ e * (2 * |v| + 1) := mul_le_mul (h1 m le_rfl) h7 (abs_nonneg _) he.le
      _ ≤ ε / 2 := by nlinarith
  simp only [v] at h5
  linarith [h4.1]

/-- A multiple of the Laplace window has a small defect at the end of a still interval. -/
theorem still_defect (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p : Window} {κ e : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hp : IsSource p (2 ^ m / 1000)) (hs : Combine.Still i j ν κ m n)
    (hm : defect i j ν p (wave m) (wave m) ≤ e) :
    defect i j ν p (wave n) (wave n) ≤ 2 * κ + 2 * e := by
  have h1 := hs n hmn le_rfl p hp
  rw [level] at h1
  have h2 := defect_add_le h hij hp.nonneg (wave n - wave m) (wave m)
  rw [sub_add_cancel] at h2
  nlinarith [sq_nonneg (two i j ν p (wave n - wave m))]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
