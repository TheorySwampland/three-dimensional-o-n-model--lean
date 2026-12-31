module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Interpolate

/-! Pay for both terms of the mismatch decomposition. The two
first-moment estimates may hold on dependent subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z : ι → Ω → ℝ} {a b : ℝ}

def Moment (μ : Measure Ω) (X : ι → Ω → ℝ) (a : ℝ) : Prop :=
  ∀ s : Finset ι, value μ (∏ i ∈ s, X i) ≤ a ^ s.card

variable [IsFiniteMeasure μ]

theorem mixed (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, UnitTest (X i))
    (hy : ∀ i, UnitTest (Y i)) (hX : Moment μ X (a^2)) (hY : Moment μ Y (b^2))
    (s t : Finset ι) :
    value μ ((∏ i ∈ s, X i)*(∏ i ∈ t, Y i)) ≤ a^s.card*b^t.card := by
  have hu := UnitTest.prod hx s
  have hv := UnitTest.prod hy t
  refine interpolate (pow_pos ha _) (pow_pos hb _) hu.integrable hv.integrable
    (hu.mul hv).integrable hu.nonneg hv.nonneg (hu.mul hv).square ?_ ?_
  · rw [← pow_mul,mul_comm, pow_mul]
    exact hX s
  · rw [← pow_mul,mul_comm, pow_mul]
    exact hY t

theorem combine (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, UnitTest (X i))
    (hy : ∀ i, UnitTest (Y i)) (hz : ∀ i, UnitTest (Z i))
    (h : ∀ i ω, Z i ω ≤ X i ω + Y i ω)
    (hX : Moment μ X (a^2)) (hY : Moment μ Y (b^2)) :
    Moment μ Z (a+b) := by
  intro s
  let f (t : Finset ι) := (∏ i ∈ t, X i)*(∏ i ∈ s \ t, Y i)
  have hi : ∀ t ∈ s.powerset, Integrable (f t) μ := fun t _ =>
    ((UnitTest.prod hx t).mul (UnitTest.prod hy (s \ t))).integrable
  calc
    _ ≤ value μ (∑ t ∈ s.powerset, f t) := by
      refine integral_mono (UnitTest.prod hz s).integrable (integrable_finsetSum' _ hi) ?_
      intro ω
      change (∏ i ∈ s, Z i) ω ≤ (∑ t ∈ s.powerset, f t) ω
      unfold f
      rw [← prod_add,Finset.prod_apply,Finset.prod_apply]
      exact prod_le_prod₀ (fun i _ => (hz i).nonneg ω) (fun i _ => h i ω)
    _ = ∑ t ∈ s.powerset, value μ (f t) := by
      simp only [value,Finset.sum_apply]
      exact integral_finsetSum _ hi
    _ ≤ ∑ t ∈ s.powerset, a^t.card * b^(s \ t).card :=
      sum_le_sum fun t _ => mixed ha hb hx hy hX hY t (s \ t)
    _ = _ := by
      simpa only [prod_const] using (prod_add (fun _ => a) (fun _ => b) s).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
