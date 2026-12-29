module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Product
import Mathlib.Tactic.Positivity

/-! # Convergence of finite angular partition functions and periodic readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open StatisticalMechanics PhaseDiagram
open Equator.Plane (digit coordinate)
open Equator.Plane.Angle (turn step)
open MeasureTheory Filter
open scoped Topology


open scoped Classical

variable {T : Type} [Fintype T] [AddCommGroup T]

def field (n : ℕ) (u : T → Bits n) : PeriodicConfig 2 T := fun i => spin n (u i)

omit [Fintype T] [AddCommGroup T] in
theorem field_tendsto (η : PeriodicConfig 2 T) :
    Tendsto (fun n => field n (record n η)) atTop (𝓝 η) :=
  tendsto_pi_nhds.mpr fun i => spin_tendsto (η i)

variable (β : ℝ) (p : Site →+ T)

def value (n : ℕ) (u : T → Bits n) := torusWeight β p (field n u)

def partition (n : ℕ) : ℝ :=
  (Fintype.card (T → Bits n) : ℝ)⁻¹ * ∑ u, value β p n u

theorem partition_pos (n : ℕ) : 0 < partition β p n := by
  have hcard := Fintype.card_pos (α := T → Bits n)
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

theorem value_tendsto (η : PeriodicConfig 2 T) :
    Tendsto (fun n => value β p n (record n η)) atTop (𝓝 (torusWeight β p η)) :=
  ((continuous_torusWeight 2 β p).tendsto η).comp (field_tendsto η)

theorem partition_tendsto :
    Tendsto (partition β p) atTop (𝓝 (torusPartition 2 β p)) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_torusWeight 2 β p).continuousOn
  exact record_limit (value β p) (C := M) (fun _ _ => hM _ (Set.mem_univ _))
    (.of_forall (value_tendsto β p))

def average (n : ℕ) (F : (T → Bits n) → ℂ) : ℂ :=
  (partition β p n)⁻¹ • ((Fintype.card (T → Bits n) : ℝ)⁻¹ •
    ∑ u, value β p n u • F u)

theorem torus_integral (f : PeriodicConfig 2 T → ℂ) :
    (∫ η, f η ∂(torusLaw 2 β p).toMeasure) =
      (torusPartition 2 β p)⁻¹ • ∫ η, torusWeight β p η • f η ∂spinProduct 2 T := by
  let z := torusPartition 2 β p
  have hm := ((continuous_torusWeight 2 β p).div_const z).measurable.ennreal_ofReal
  change (∫ η, f η ∂(spinProduct 2 T).withDensity
    (fun η => ENNReal.ofReal (torusWeight β p η / z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  apply integral_congr_ae
  filter_upwards with η
  have hw : 0 < torusWeight β p η := Real.exp_pos _
  rw [ENNReal.toReal_ofReal (div_pos hw (torusPartition_pos 2 β p)).le,div_eq_mul_inv,
    mul_comm, mul_smul]

theorem average_tendsto (F : ∀ n, (T → Bits n) → ℂ)
    {f : PeriodicConfig 2 T → ℂ} {C : ℝ} (hb : ∀ n u, ‖F n u‖ ≤ C)
    (hf : ∀ᵐ η ∂spinProduct 2 T, Tendsto (fun n => F n (record n η)) atTop (𝓝 (f η))) :
    Tendsto (fun n => average β p n (F n)) atTop
      (𝓝 (∫ η, f η ∂(torusLaw 2 β p).toMeasure)) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_torusWeight 2 β p).continuousOn
  rw [torus_integral]
  refine ((partition_tendsto β p).inv₀ (torusPartition_pos 2 β p).ne').smul
    (record_limit (fun n u => value β p n u • F n u) (C := M*C) ?_ ?_)
  · intro n u
    rw [norm_smul]
    exact mul_le_mul (hM _ (Set.mem_univ _)) (hb n u) (norm_nonneg _)
      ((norm_nonneg _).trans (hM (field n u) (Set.mem_univ _)))
  · filter_upwards [hf] with η hη
    exact (value_tendsto β p η).smul hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
