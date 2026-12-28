module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Nonzero

/-!
# A degree-three local source from the microscopic response

Use an empty family of magnetic probes to apply the diagonal gap
argument to the whole sector. Vanishing in both sectors at degree
three would make both projections of the cell response small.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction Filter
open scoped Topology

variable {c : Part} {p : ℝ}

open Critical Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian Response

/-- With no tests every local insertion is invisible. -/
theorem zeroAt_iff_closed_empty (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    ZeroAt c p ↔ ClosedAt ν (fun _ _ => ∅) c p := by
  refine ⟨fun hz n hn Z hd _ => hz n hn Z hd, fun hc n hn Z hd => hc n hn Z hd ?_⟩
  intro m d _
  exact Eventually.of_forall fun _ _ _ _ _ _ _ hF => False.elim hF

/-- Vanishing persists on a right neighborhood of the endpoint. -/
theorem ZeroAt.above (hz : ZeroAt c p) (hp : 0 ≤ p)
    (hc : PredictionComparison IsBoundedObservable) :
    ∃ δ : ℝ, 0 < δ ∧ ZeroAt c (p + δ) := by
  obtain ⟨δ, hδ, he⟩ := ((zeroAt_iff_closed_empty (freeCube 1)).mp hz).above hp hc
  exact ⟨δ, hδ, (zeroAt_iff_closed_empty _).mpr he⟩

/-- Normalize the prediction at a maximizing wall while retaining the
original degree in the diagonal limit. -/
theorem unit_of_not_zero (hz : ¬ ZeroAt c p) (hp : 0 ≤ p)
    (hc : PredictionComparison IsBoundedObservable) :
    ∃ (n : ℕ → ℕ) (Z : Local c n), Tendsto n atTop atTop ∧ Z.Degree p ∧
      ∀ j, prediction (Z.X j) (n j) = 1 := by
  let q (i : ℕ) := p + 1 / ((i : ℝ) + 1)
  have hq : Tendsto q atTop (𝓝 p) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add p
  have hf := (zeroAt_iff_closed_empty (freeCube 1)).not.mp hz
  have hrow (i : ℕ) : Nonempty (Row (freeCube 1) (fun _ _ => ∅) c i (q i)) := by
    have hi : p < q i := lt_add_of_pos_right _ (by positivity)
    exact row_of_failure hc hf (hp.trans hi.le) hi i
  let s (i : ℕ) := Classical.choice (hrow i)
  exact ⟨_, Row.diagonal s, Row.grows s, Row.degree s hq, fun j => (s j).unit⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {Q : Microscopic}

/-- The positive magnetic detector rules out simultaneous vanishing in
the diagonal and shear sectors. -/
theorem exists_not_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hq : CellResponse ν z Q) : ∃ c : Part, ¬ ZeroAt c 3 := by
  by_contra! hf
  refine (hq.not_small hν hS h ht) fun c => ?_
  have hc := predictionComparison ht
  obtain ⟨δ, hδ, hz⟩ := (hf c).above (by norm_num) hc
  exact hz.small (lt_add_of_pos_right _ hδ) (hc.admissible c) (hq.estimate c)

/-- A shrinking local source at degree three with prediction exactly
one at each selected radius. -/
theorem exists_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hq : CellResponse ν z Q) :
    ∃ (c : Part) (n : ℕ → ℕ) (Z : Local c n), Tendsto n atTop atTop ∧ Z.Degree 3 ∧
      ∀ j, prediction (Z.X j) (n j) = 1 := by
  obtain ⟨c, hz⟩ := exists_not_zero hν hS h ht hq
  exact ⟨c, unit_of_not_zero hz (by norm_num) (predictionComparison ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
