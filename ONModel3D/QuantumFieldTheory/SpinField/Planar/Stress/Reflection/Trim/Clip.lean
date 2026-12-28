module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry

/-!
# Clipping the predicted observable

A signed coordinate permutation commutes with a Gibbs update on a cube.
The symmetric clipping function preserves each resulting parity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open StatisticalMechanics NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

namespace Trim

open OrderedPhase.Wall

def clip (a z : ℝ) := min a (max (-a) z)

def excess (a z : ℝ) : ℝ := if a < |z| then 1 else 0

theorem clip_bound {a : ℝ} (ha : 0 ≤ a) (z : ℝ) : |clip a z| ≤ a :=
  abs_le.mpr ⟨le_min (neg_le_self ha) (le_max_left _ _), min_le_left _ _⟩

theorem clip_neg {a : ℝ} (ha : 0 ≤ a) (z : ℝ) : clip a (-z) = -clip a z := by
  unfold clip
  grind

theorem clip_error {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    |z - clip a z| = |z| * excess a z - a * excess a z := by
  by_cases h : a < |z|
  · rw [excess, ite_eq_left h, mul_one, mul_one]
    rcases lt_abs.mp h with h | h
    · rw [clip, min_eq_left (h.le.trans (le_max_right _ _)), abs_of_pos (ha.trans_lt h),
        abs_of_pos (sub_pos.mpr h)]
    · have h' : z < -a := by linarith
      rw [clip, max_eq_left h'.le, min_eq_right (neg_le_self ha),
        abs_of_neg (h'.trans_le (neg_nonpos.mpr ha)), abs_of_neg (sub_neg.mpr h')]
      ring
  · obtain ⟨hl, hr⟩ := abs_le.mp (le_of_not_gt h)
    simp only [excess, ite_eq_right h, clip, max_eq_right hl, min_eq_right hr,
      sub_self, abs_zero, mul_zero]

variable {X : Observable} {a : ℝ}

theorem bounded_clip (ha : 0 ≤ a) (hx : Measurable X) :
    IsBoundedObservable (fun ω => clip a (X ω)) :=
  ⟨measurable_const.min (measurable_const.max hx), a, fun _ => clip_bound ha _⟩

theorem bounded_excess (a : ℝ) (hx : Measurable X) :
    IsBoundedObservable (fun ω => excess a (X ω)) :=
  ⟨Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hx)) measurable_const measurable_const,
    1, fun ω => by dsimp only [excess]; split <;> norm_num⟩

theorem parity (ha : 0 ≤ a) (hx : IsBoundedObservable X) (r : ℕ) :
    PreservesParity X (fun ω => clip a (gibbsAverage (box r) X ω)) := by
  intro π s δ hδ hp ω
  let θ := signedPermutation π (direction ∘ s)
  have he : ∀ i, (direction ∘ s) i = 1 ∨ (direction ∘ s) i = -1 := by
    intro i
    cases h : s i <;> simp [direction, h]
  have ht : gibbsAverage (box r) X (ω ∘ θ) =
      gibbsAverage (box r) (fun τ => X (τ ∘ θ)) ω := by
    rw [gibbsAverage_finite hx.1, gibbsAverage_finite (hx.reindex _).1]
    exact (update_expectation_comp (signedPermutation_mapsBonds _ _ he)
      (signedPermutation_bijective _ _ he) (signedPermutation_stable _ _ he _) X ω).symm
  change clip a (gibbsAverage (box r) X (ω ∘ θ)) = _
  rw [ht]
  simp only [gibbsAverage, θ, hp, integral_const_mul]
  rcases hδ with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_one_mul, clip_neg ha]

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
