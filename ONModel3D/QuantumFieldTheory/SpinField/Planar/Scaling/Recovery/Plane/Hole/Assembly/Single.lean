module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Conditional

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Assembly

open MeasureTheory Finset UniqueCFT.Entropy Project
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits onRegion)

variable {α : Type} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {D Y Z A : Finset α} (hy : Y ⊆ D) (hz : Z ⊆ D)

/-- Amplitude of a hole record given its own surrounding buffer. -/
def single (μ : ProbabilityMeasure (α → Bool)) (hy : Y ⊆ D) (hz : Z ⊆ D)
    (p : Pattern D) : ℝ := Real.sqrt (Entropy.factor μ hy hz p)

omit [DecidableEq α] in
theorem single_sq (p : Pattern D) :
    single μ hy hz p ^ 2 = Entropy.factor μ hy hz p :=
  Real.sq_sqrt (Entropy.factor_nonneg μ hy hz p)

theorem single_fixed (hd : Disjoint A (Y ∪ Z)) : Fixed A (single μ hy hz) := by
  intro p q hpq
  rw [single, single, Entropy.factor, Entropy.factor,
    restrict_eq hy (hd.mono_right subset_union_left) hpq,
    restrict_eq hz (hd.mono_right subset_union_right) hpq]

theorem single_normal (hd : Disjoint Y Z) : Normalized D Y (single μ hy hz) := by
  intro x
  rw [row_eq hy]
  let p := (divide hy).symm (x, fun _ => false)
  rw [← Entropy.sum_conditional μ (restrictBits hz p) Y]
  refine sum_congr ?_ ?_
  · ext; simp
  intro y _
  have h : rest Y ((divide hy).symm (x,y)) = rest Y p :=
    (divide_rest hy x y).trans (divide_rest hy x _).symm
  rw [single_sq, Entropy.factor, restrict_eq hz hd h, divide_hole]

theorem single_local (hd : Disjoint Y Z) :
    T D Y (single μ hy hz) =
      onRegion (union_subset hy hz)
        (control Y Z (single μ subset_union_left subset_union_right)) :=
  T_onRegion hy hz hd _ fun _ => rfl

theorem normal_empty (D : Finset α) : Normalized D ∅ (fun _ => 1) := by
  intro x
  rw [row_eq (empty_subset D)]
  simp [UniqueCFT.Entropy.Pattern]

theorem matrix_empty (D : Finset α) : T D ∅ (fun _ => 1) = 1 := by
  have hrest (p q : Pattern D) : rest ∅ p = rest ∅ q ↔ p = q := by
    rw [agree]
    exact ⟨fun h => funext fun i => h i (notMem_empty _), fun h _ _ => congrFun h _⟩
  unfold T
  rw [← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Pattern D))]
  congr 1
  ext p q
  simp only [entries_apply,hrest,Matrix.one_apply,one_mul,Complex.ofReal_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Assembly
end
