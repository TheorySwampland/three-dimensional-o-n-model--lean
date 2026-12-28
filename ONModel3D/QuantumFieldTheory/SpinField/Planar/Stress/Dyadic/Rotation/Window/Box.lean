module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Orthogonal

/-! # Volume bounds for time slabs, uniformly in the frame -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Metric

/-- The supremum norm makes this a cube of side length `2*D`. -/
def cube (D : ℝ) : Set (Point 2) := closedBall 0 D

def region (n : ℕ) (D : ℝ) : Set (Config 2 n) :=
  Set.univ.pi fun _ => cube D

variable {D r : ℝ}

theorem cube_measurable (D : ℝ) : MeasurableSet (cube D) := measurableSet_closedBall

theorem cube_finite (D : ℝ) : volume (cube D) ≠ ⊤ :=
  (isCompact_closedBall _ _).measure_lt_top.ne

theorem mem_cube_iff (D : ℝ) (x : Point 2) : x ∈ cube D ↔ ‖x‖ ≤ D := by
  rw [cube, mem_closedBall, dist_zero_right]

theorem cube_mass (hD : 0 ≤ D) : volume.real (cube D) = (2 * D)^3 := by
  rw [cube, closedBall_pi _ hD, Measure.real_def, volume_pi_pi]
  simp only [Pi.zero_apply, Real.closedBall_eq_Icc, Real.volume_Icc, zero_add,
    zero_sub, sub_neg_eq_add, ← two_mul, Fin.prod_const, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * D)]

theorem region_measurable (n : ℕ) (D : ℝ) : MeasurableSet (region n D) :=
  MeasurableSet.univ_pi fun _ => cube_measurable _

theorem region_measure (n : ℕ) (D : ℝ) :
    (volume : Measure (Config 2 n)).restrict (region n D) =
      Measure.pi (fun _ => (volume : Measure (Point 2)).restrict (cube D)) :=
  Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure (Point 2))) (fun _ => cube D)

theorem region_finite (n : ℕ) (D : ℝ) : volume (region n D) ≠ ⊤ := by
  rw [← isFiniteMeasure_restrict, region_measure]
  have : IsFiniteMeasure ((volume : Measure (Point 2)).restrict (cube D)) :=
    isFiniteMeasure_restrict.mpr (cube_finite _)
  infer_instance

theorem region_mass (n : ℕ) (hD : 0 ≤ D) :
    volume.real (region n D) = ((2 * D)^3)^n := by
  rw [region, Measure.real_def, volume_pi_pi, Fin.prod_const, ENNReal.toReal_pow]
  exact congrArg (· ^ n) (cube_mass hD)

private def stripe (D r c : ℝ) (t : Fin 3) : Set (Point 2) :=
  Set.univ.pi fun i => if i = t then Set.Icc (c-r) (c+r) else Set.Icc (-D) D

private theorem stripe_measurable (D r c : ℝ) (t : Fin 3) : MeasurableSet (stripe D r c t) :=
  MeasurableSet.univ_pi fun i => by split <;> exact measurableSet_Icc

private theorem stripe_mass (hD : 0 ≤ D) (hr : 0 ≤ r) (c : ℝ) (t : Fin 3) :
    volume.real (stripe D r c t) = 2 * r * (2 * D)^2 := by
  rw [stripe, Measure.real_def, volume_pi_pi]
  have h₁ : c+r-(c-r) = 2*r := by ring
  have h₂ : D - -D = 2*D := by ring
  fin_cases t <;>
    simp [Fin.prod_univ_succ, Real.volume_Icc, h₁, h₂, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal hD] <;> ring

/-- Uniform over the center, one arbitrary coordinate in a moving frame
uses one small factor `r`, however large the other coordinates are. -/
theorem slab_mass (hD : 1 ≤ D) (hr : 0 ≤ r) (c : ℝ) (t : Fin 3) (g : SpinGroup 3) :
    (volume.restrict (cube D)).real {x | |turn g x t - c| < r} ≤ r * (4 * D)^3 := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let S := stripe (2*D) r c t
  have hs : MeasurableSet S := stripe_measurable _ _ _ _
  have ht := Root.Frame.turn_preserving g
  have he := ht.measure_preimage hs.nullMeasurableSet
  have hfin : volume (turn g ⁻¹' S) ≠ ⊤ := by
    rw [he]
    exact (isCompact_univ_pi fun i => show IsCompact
      (if i = t then Set.Icc (c-r) (c+r) else Set.Icc (-(2*D)) (2*D)) from
      by split <;> exact isCompact_Icc).measure_lt_top.ne
  have hi : {x | |turn g x t - c| < r} ∩ cube D ⊆ turn g ⁻¹' S := by
    rintro x ⟨hx, hx'⟩ i _
    change |turn g x t - c| < r at hx
    change turn g x i ∈ if i = t then Set.Icc (c-r) (c+r) else Set.Icc (-(2*D)) (2*D)
    split
    · subst i
      rw [Set.mem_Icc]
      constructor <;> linarith only [abs_lt.mp hx]
    · have hv := (norm_le_pi_norm (turn g x) i).trans ((Grid.turn_le _ _).trans
        (mul_le_mul_of_nonneg_left ((mem_cube_iff _ _).mp hx') zero_le_two))
      simpa only [Set.mem_Icc, Real.norm_eq_abs, abs_le] using hv
  rw [Measure.real_def, Measure.restrict_apply' (cube_measurable _)]
  refine (measureReal_mono hi hfin).trans ?_
  rw [Measure.real_def, he, ← Measure.real_def, stripe_mass (by positivity : 0 ≤ 2*D) hr]
  calc
    _ ≤ 2 * r * (2 * (2 * D))^2 * (2 * D) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
