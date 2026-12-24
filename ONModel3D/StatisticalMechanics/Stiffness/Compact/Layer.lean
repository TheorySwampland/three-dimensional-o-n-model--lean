module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Slab

/-! The mean square of a random array on a slab is at most the relative thickness
times its mean square on the box and the mean slopes of its square.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Site → Ω → ℝ}

theorem slab_eq (n : ℕ) (a : Fin 3) (s r : ℝ) :
    slab n a s r = Geometry.slab (fun _ => -(n:ℤ)) (2 * n + 1) a s r := by
  rw [slab, Geometry.box_eq_cube]
  rfl

theorem slab_subset (n : ℕ) (a : Fin 3) (s r : ℝ) : slab n a s r ⊆ box n :=
  Finset.filter_subset _ _

theorem slab_mean_le (hV : ∀ x, MemLp (V x) 2 μ) (n : ℕ) (a : Fin 3) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (2 * n + 1) * ∑ x ∈ slab n a s r, ∫ ω, V x ω ^ 2 ∂μ ≤ (2 * r + 1) *
      (∑ x ∈ box n, ∫ ω, V x ω ^ 2 ∂μ + (2 * n + 1) * ∑ e ∈ Geometry.bondsIn (box n),
        ∫ ω, |(V (target e) ω - V e.1 ω) * (V (target e) ω + V e.1 ω)| ∂μ) := by
  have h := Geometry.slab_le (a := fun _ => -(n:ℤ)) (n := 2 * n + 1) (i := a) (by positivity)
    (f := fun x => ∫ ω, V x ω ^ 2 ∂μ) (fun x => integral_nonneg fun _ => sq_nonneg _) hr s
  rw [← slab_eq, ← Geometry.box_eq_cube] at h
  push_cast at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_)
    (by positivity)) _
  rw [Geometry.slope, ← integral_sub (hV _).integrable_sq (hV _).integrable_sq]
  refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (.of_forall fun ω => ?_))
  change |_| = |_|
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
