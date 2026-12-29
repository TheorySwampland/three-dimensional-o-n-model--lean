module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Period
import Mathlib.Tactic.Positivity

/-! Finite angle sums with a chosen representative use that same
representative in both the Gibbs weight and the observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology BigOperators

variable {T : Type} [Fintype T] [AddCommGroup T]
  (F : ∀ n, Angular.Bits n → Spin 2) (β : ℝ) (p : Site →+ T)

def weightWith (n : ℕ) (u : T → Angular.Bits n) : ℝ := torusWeight β p (F n ∘ u)

variable [hT : DecidableEq T]

def partitionWith (n : ℕ) : ℝ :=
  (Fintype.card (T → Angular.Bits n) : ℝ)⁻¹ * ∑ u, weightWith F β p n u

def averageWith (n : ℕ) (f : (T → Angular.Bits n) → ℂ) : ℂ :=
  (partitionWith F β p n)⁻¹ • ((Fintype.card (T → Angular.Bits n) : ℝ)⁻¹ •
    ∑ u, weightWith F β p n u • f u)

theorem partitionWith_pos (n : ℕ) : 0 < partitionWith F β p n := by
  have hcard := Fintype.card_pos (α := T → Angular.Bits n)
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

omit hT in
theorem weightWith_tendsto (ht : ∀ x, Tendsto (fun n => F n (Angular.read n x)) atTop (𝓝 x))
    (η : PeriodicConfig 2 T) :
    Tendsto (fun n => weightWith F β p n (Angular.record n η)) atTop (𝓝 (torusWeight β p η)) :=
  ((continuous_torusWeight 2 β p).tendsto η).comp (tendsto_pi_nhds.mpr fun i => ht (η i))

theorem partitionWith_tendsto (ht : ∀ x, Tendsto (fun n => F n (Angular.read n x)) atTop (𝓝 x)) :
    Tendsto (partitionWith F β p) atTop (𝓝 (torusPartition 2 β p)) := by
  have h : hT = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hT
  classical
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_torusWeight 2 β p).continuousOn
  exact Angular.record_limit (weightWith F β p) (C := M) (fun _ _ => hM _ (Set.mem_univ _))
    (.of_forall (weightWith_tendsto F β p ht))

theorem averageWith_tendsto (ht : ∀ x, Tendsto (fun n => F n (Angular.read n x)) atTop (𝓝 x))
    (f : ∀ n, (T → Angular.Bits n) → ℂ) {g : PeriodicConfig 2 T → ℂ} {C : ℝ}
    (hb : ∀ n u, ‖f n u‖ ≤ C)
    (hf : ∀ᵐ η ∂spinProduct 2 T, Tendsto (fun n => f n (Angular.record n η)) atTop (𝓝 (g η))) :
    Tendsto (fun n => averageWith F β p n (f n)) atTop
      (𝓝 (∫ η, g η ∂(torusLaw 2 β p).toMeasure)) := by
  have h : hT = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hT
  classical
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_torusWeight 2 β p).continuousOn
  rw [Angular.torus_integral]
  refine ((partitionWith_tendsto F β p ht).inv₀ (torusPartition_pos 2 β p).ne').smul
    (Angular.record_limit (fun n u => weightWith F β p n u • f n u) (C := M*C) ?_ ?_)
  · intro n u
    rw [norm_smul]
    exact mul_le_mul (hM _ (Set.mem_univ _)) (hb n u) (norm_nonneg _)
      ((norm_nonneg _).trans (hM (F n ∘ u) (Set.mem_univ _)))
  · filter_upwards [hf] with η hη
    exact (weightWith_tendsto F β p ht η).smul hη

theorem partitionWith_spin (n : ℕ) : partitionWith Angular.spin β p n = Angular.partition β p n := by
  have h : hT = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hT
  rfl

theorem averageWith_spin (n : ℕ) (f : (T → Angular.Bits n) → ℂ) :
    averageWith Angular.spin β p n f = Angular.average β p n f := by
  have h : hT = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hT
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus
end
