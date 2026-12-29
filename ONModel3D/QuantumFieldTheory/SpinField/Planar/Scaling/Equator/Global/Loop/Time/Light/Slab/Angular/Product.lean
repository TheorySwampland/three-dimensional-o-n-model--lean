module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Representative
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Product cubature for angular words and varying readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open StatisticalMechanics PhaseDiagram
open Equator.Plane (digit coordinate)
open Equator.Plane.Angle (turn step)
open MeasureTheory Filter
open scoped Topology


open scoped Classical

variable {T : Type} [Fintype T]

def record (n : ℕ) (η : T → Spin 2) (i : T) := read n (η i)

omit [Fintype T] in
theorem record_measurable (n : ℕ) : Measurable (record (T := T) n) :=
  Measurable.of_eval fun i => (read_measurable n).comp (measurable_pi_apply i)

theorem record_mass {n : ℕ} (u : T → Bits n) :
    (spinProduct 2 T).real (record n ⁻¹' {u}) = (Fintype.card (T → Bits n) : ℝ)⁻¹ := by
  have he : record n ⁻¹' {u} = Set.pi Set.univ (fun i => read n ⁻¹' {u i}) := by
    ext η
    rw [Set.mem_univ_pi]
    exact funext_iff
  rw [he,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ i, (sphereLaw 2).real (read n ⁻¹' {u i})) = _
  simp only [read_mass, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Nat.cast_pow, inv_pow]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem record_integral (n : ℕ) (F : (T → Bits n) → E) :
    (∫ η, F (record n η) ∂spinProduct 2 T) =
      (Fintype.card (T → Bits n) : ℝ)⁻¹ • ∑ u, F u := by
  have hf : Measurable F := measurable_of_finite _
  have hi : Integrable F ((spinProduct 2 T).map (record n)) :=
    Integrable.of_bound hf.aestronglyMeasurable (∑ u, ‖F u‖)
      (.of_forall fun u => Finset.single_le_sum (fun v _ => norm_nonneg (F v)) (Finset.mem_univ u))
  rw [← integral_map (record_measurable n).aemeasurable hf.aestronglyMeasurable,
    integral_fintype hi, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [map_measureReal_apply (record_measurable n) (measurableSet_singleton _),record_mass]

/-- Convergence of finite angle averages. The readings may depend on
the depth and need only converge on the recorded spins. -/
theorem record_limit (F : ∀ n, (T → Bits n) → E) {f : (T → Spin 2) → E}
    {C : ℝ} (hb : ∀ n u, ‖F n u‖ ≤ C)
    (hf : ∀ᵐ η ∂spinProduct 2 T, Tendsto (fun n => F n (record n η)) atTop (𝓝 (f η))) :
    Tendsto (fun n => (Fintype.card (T → Bits n) : ℝ)⁻¹ • ∑ u, F n u)
      atTop (𝓝 (∫ η, f η ∂spinProduct 2 T)) := by
  simp_rw [← record_integral]
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((measurable_of_finite (F n)).comp (record_measurable n)).aestronglyMeasurable)
    (integrable_const C) (fun n => .of_forall fun _ => hb n _) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
