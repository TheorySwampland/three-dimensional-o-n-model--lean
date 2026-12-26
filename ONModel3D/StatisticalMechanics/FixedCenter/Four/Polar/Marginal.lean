module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Mesh

/-! Each observed value has the expected planar Gaussian law.
The last-value statement includes the empty path at variance zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

theorem mesh_marginal (hΔ : 0 < Δ) (D : ℂ) {k : ℕ} (hk : k ≤ m) :
    MeasurePreserving (fun W => 1 + ((k * Δ : ℝ) : ℂ) * D + planar (Mesh.X W k))
      (Mesh.law m (Fin 2) Δ) (Normal.gauss (k*Δ) (1 + ((k * Δ : ℝ) : ℂ) * D)) := by
  have hm : MeasurePreserving (fun W => Mesh.X W k) (Mesh.law m (Fin 2) Δ)
      (Mesh.step (Fin 2) (k*Δ)) :=
    ⟨(Mesh.continuous_X k).measurable, Mesh.map_X m (Fin 2) hΔ hk⟩
  exact (Normal.shift _ _).comp ((planar_preserving _).comp hm)

theorem evaluate (hΔ : 0 < Δ) (D : ℂ) (j : Fin m) :
    MeasurePreserving (fun z => z j) (law m Δ D)
      (Normal.gauss (time Δ j) (1 + (time Δ j : ℂ) * D)) := by
  have hp := position_preserving m Δ D
  refine ⟨measurable_pi_apply _, ?_⟩
  rw [← hp.map_eq, Measure.map_map (measurable_pi_apply _) hp.measurable]
  have he : time Δ j = ((j.val+1 : ℕ) : ℝ) * Δ := by simp [time]
  have ht := mesh_marginal hΔ D (k := j.val+1) (m := m) j.isLt
  simpa only [Function.comp_def, position, he] using ht.map_eq

theorem last_preserving (m : ℕ) (hΔ : 0 < Δ) (D : ℂ) :
    MeasurePreserving last (law m Δ D) (Normal.gauss (m*Δ) (1 + ((m*Δ:ℝ):ℂ) * D)) := by
  have hp := position_preserving m Δ D
  refine ⟨continuous_last.measurable, ?_⟩
  rw [← hp.map_eq, Measure.map_map continuous_last.measurable hp.measurable]
  simp only [Function.comp_def, last_position]
  exact (mesh_marginal hΔ D le_rfl).map_eq

theorem last_gaussian (m : ℕ) (hΔ : 0 < Δ) (A C : ℂ) :
    MeasurePreserving last (law m Δ (A * conj C))
      (Normal.gauss (m * Δ) (Normal.localMean (m * Δ) A C)) := by
  simpa only [Normal.localMean, mul_assoc] using last_preserving m hΔ (A * conj C)

theorem centered (hΔ : 0 < Δ) (j : Fin m) :
    MeasurePreserving (fun z => z j) (law m Δ 0) (Normal.gauss (time Δ j) 1) := by
  simpa only [mul_zero, add_zero] using evaluate hΔ 0 j

theorem last_centered (m : ℕ) (hΔ : 0 < Δ) :
    MeasurePreserving last (law m Δ 0) (Normal.gauss (m * Δ) 1) := by
  simpa only [mul_zero, add_zero] using last_preserving m hΔ 0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
