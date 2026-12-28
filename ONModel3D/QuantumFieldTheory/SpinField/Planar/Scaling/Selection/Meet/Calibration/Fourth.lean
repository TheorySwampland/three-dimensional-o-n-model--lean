module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Point
import Mathlib.Tactic.Positivity

/-! Eliminate the joint fourth-moment hypothesis at a fixed word
size. Only individual moments at a sufficiently high order are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open MeasureTheory Marker

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : I → ℕ → Ω → ℝ}

/-- Only one-point moments are needed uniformly in the remaining
depth. Their constants may depend on the point and the moment. -/
structure Single (μ : Measure Ω) (U : I → ℕ → Ω → ℝ) : Prop where
  measured : ∀ i j, Measurable (U i j)
  moments : ∀ p : ℕ, ∀ i, ∃ C : ℝ, ∀ j,
    Integrable (fun x => |U i j x| ^ p) μ ∧
    (∫ x, |U i j x| ^ p ∂μ) ≤ C

theorem finite_bound (S : Finset I) (v : I → ℝ) :
    ((∏ i ∈ S, v i)^2)^2 ≤ 1 + ∑ i ∈ S, |v i| ^ (S.card*4) := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i,hi,he⟩ := exists_max_image S (fun j => |v j|) hs
  have hm : |∏ j ∈ S, v j| ≤ |v i| ^ S.card := by
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) he).trans_eq (prod_const _)
  rw [← pow_mul, ← pow_abs_two_mul (n := 2) (∏ j ∈ S, v j)]
  refine (pow_le_pow_left₀ (abs_nonneg _) hm _).trans ?_
  rw [← pow_mul]
  exact le_add_of_nonneg_of_le zero_le_one
    (single_le_sum (f := fun j => |v j| ^ (S.card*4)) (fun _ _ => by positivity) hi)

theorem Single.fourth (h : Single μ U) (S : Finset I) :
    ∃ D ≥ (0:ℝ), ∀ m : I → ℕ,
      Integrable (fun x => ((∏ i ∈ S, U i (m i) x)^2)^2) μ ∧
      (∫ x, ((∏ i ∈ S, U i (m i) x)^2)^2 ∂μ) ≤ D^2 := by
  choose C he using h.moments (S.card*4)
  let A := (∫ _x, (1:ℝ) ∂μ) + ∑ i ∈ S, C i
  refine ⟨√(max A 0), Real.sqrt_nonneg _, fun m => ?_⟩
  let u (x : Ω) := ((∏ i ∈ S, U i (m i) x)^2)^2
  let z i (x : Ω) := |U i (m i) x| ^ (S.card*4)
  have hz (i : I) (_ : i ∈ S) : Integrable (z i) μ := (he i (m i)).1
  have hg := integrable_finsetSum S hz
  have hi : Integrable (fun x => 1 + ∑ i ∈ S, z i x) μ := (integrable_const _).add hg
  have hm : Measurable u := ((Finset.measurable_prod S (f := fun i => U i (m i))
    (fun _ _ => h.measured _ _)).pow_const _).pow_const _
  have hb (x : Ω) : u x ≤ 1 + ∑ i ∈ S, z i x := finite_bound S (fun i => U i (m i) x)
  have hu := hi.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hb)
  refine ⟨hu, (integral_mono hu hi hb).trans ?_⟩
  rw [integral_add (integrable_const _) hg, integral_finsetSum _ hz,
    Real.sq_sqrt (le_max_right _ _)]
  exact (add_le_add_right (sum_le_sum fun i _ => (he i (m i)).2) _).trans (le_max_left A _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
