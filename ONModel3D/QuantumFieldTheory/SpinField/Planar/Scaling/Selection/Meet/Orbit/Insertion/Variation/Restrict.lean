module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Algebra.Definition

/-! Row restrictions preserve all moment estimates. On rows satisfying
a wider test the connected reading splits into the two disjoint cases
of the inner test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {f f' : ℕ → regular hk}

def restrict (P : ℕ → Prop) (f : ℕ → regular hk) (n : ℕ) :=
  if P n then f n else 0

theorem restrict_moderate (P : ℕ → Prop) (hf : Moderate f) : Moderate (restrict P f) := by
  intro p hp
  obtain ⟨d,C,hC,h⟩ := hf p hp
  refine ⟨d,C,hC,?_⟩
  filter_upwards [h] with n hn
  refine le_trans ?_ hn
  by_cases hP : P n
  · simp [restrict,hP]
  simp [restrict,hP,moment_zero hk,moment_nonneg]

theorem restrict_close (P : ℕ → Prop) (hf : Close f f') : Close (restrict P f) (restrict P f') := by
  intro p hp d
  have hw (n) : 0 ≤ weight d n := zero_le_one.trans (weight_one d n)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (moment_nonneg _ _)) (fun n => ?_)
    (hf p hp d)
  refine mul_le_mul_of_nonneg_left ?_ (hw n)
  by_cases hP : P n
  · simp [restrict,hP]
  simp [restrict,hP,moment_zero hk,moment_nonneg]

variable {ι : Type*} [DecidableEq ι]

theorem covariance_zero (T : (ι →₀ ℕ) → Module.End ℝ (regular hk)) (f : regular hk) (d : ι →₀ ℕ) :
    covariance T f 0 d = 0 := by
  have hz (x : regular hk) : times x 0 = 0 := map_zero (multiply x)
  simp [covariance,convolve,hz]

theorem restrict_bracket (w : ℕ → Density ι e) (S : ℕ → Finset Site)
    (P Q : ℕ → Prop) (h : ∀ n, P n → Q n) (f g : ℕ → regular hk) (d : ι →₀ ℕ) :
    restrict Q (bracket w S f g d) =
      bracket w S f (restrict P g) d +
      bracket w S f (restrict (fun n => ¬ P n ∧ Q n) g) d := by
  funext n
  by_cases hp : P n
  · simp [restrict,bracket,hp,h n hp,covariance_zero]
  by_cases hq : Q n <;> simp [restrict,bracket,hp,hq,covariance_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
