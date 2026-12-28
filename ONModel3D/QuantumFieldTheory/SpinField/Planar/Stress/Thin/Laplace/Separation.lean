module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Separated

/-! # A common pinning price for the supports of two spatial tests -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

open StatisticalMechanics NonGaussian
variable {s q : ℕ → ℕ}

theorem separation (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) (hf : TestBound f 0 ε M)
    {d : ℝ} (hd : 0 < d) (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 → d ≤ ‖x-y‖) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop,
      Separated ν.toMeasure (H ν (s n)) (active (q n) f) (active (q n) g) D := by
  obtain ⟨D, hD, hb⟩ := Thin.separated hν ht (div_nonneg hf.pos.le hd.le)
  have hq' : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  refine ⟨D, hD, ?_⟩
  filter_upwards [hq.eventually (eventually_gt_atTop 0), hq'.eventually
    (eventually_ge_atTop (5/d))] with n hn hn'
  refine hb (d * q n) ((div_le_iff₀' hd).mp hn') 0 _ _ ?_ ?_ _ (hs n)
  · intro i hi
    have hu : ‖Law.point (q n) i - 0‖ ≤ ε := le_of_not_gt fun h =>
      (Finset.mem_filter.mp hi).2 (hf.outside _ h)
    have he : Law.point (q n) 0 = 0 := by ext; simp [Law.point]
    rw [point_distance hn, he, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
    exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
  · intro i hi j hj
    rw [point_distance hn]
    exact mul_le_mul_of_nonneg_right
      (hsep _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2) (Nat.cast_nonneg _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
