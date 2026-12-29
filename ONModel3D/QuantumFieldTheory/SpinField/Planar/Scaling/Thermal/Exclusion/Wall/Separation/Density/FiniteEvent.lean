module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Threshold

/-! For the chosen finite record, every event is fixed before the
lattice limit. This suffices for scores that may still change with
the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {X Y Z G H : Reading} {D A B : Set Site} {T : Finset Site} {C ε : ℝ}

variable {α : Type}

def event (u : Spin → α) (D : Set α) : Reading :=
  fun σ => D.indicator (fun _ => (1:ℝ)) (u σ)

def EventBound (u : Spin → α) (Z : Reading) (C η : ℝ) : Prop :=
  ∀ E : Set α, (∫ σ, Z σ * event u E σ ∂vacuum)^2 ≤ C * (∫ σ, event u E σ ∂vacuum) + η

theorem event_transfer (hc : 0 < C) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ η > (0:ℝ), ∀ {α : Type} (u : Spin → α) (Z : Reading)
      (g : α → ℝ), Integrable Z vacuum → (∀ σ, 0 ≤ Z σ) → EventBound u Z C η →
      Valid (fun σ => g (u σ)) → (∫ σ, g (u σ) ∂vacuum) < δ →
      (∫ σ, Z σ * g (u σ) ∂vacuum) < ε := by
  classical
  obtain ⟨δ,hδ,η,hη,hr⟩ := small_square hc (half_pos he)
  let M := Real.sqrt (C+1)
  have hM : 0 < M := by unfold M; positivity
  let t := ε/2/M
  have ht : 0 < t := div_pos (half_pos he) hM
  refine ⟨t*δ,mul_pos ht hδ,min η 1,lt_min hη one_pos,?_⟩
  intro α u Z g hz hn hb hx hs
  have hm : (∫ σ, Z σ ∂vacuum) ≤ M := by
    have hu := hb Set.univ
    simp only [event,Set.indicator_univ,mul_one,integral_const,probReal_univ,one_smul] at hu
    exact Real.le_sqrt_of_sq_le (hu.trans (add_le_add le_rfl (min_le_right ..)))
  let D := {x | t < g x}
  let Y : Reading := fun σ => if t < g (u σ) then 1 else 0
  have hy : Valid Y := by
    refine ⟨Measurable.ite (measurableSet_lt measurable_const hx.1)
      measurable_const measurable_const,fun σ => ?_⟩
    unfold Y
    split <;> simp
  have hd : event u D = Y := by
    funext σ
    by_cases h : t < g (u σ) <;> simp [event,D,Y,h]
  have hi (σ) : t * Y σ ≤ g (u σ) ∧ g (u σ) ≤ t + Y σ := by
    have h₁ : g (u σ) ∈ Set.Icc (0:ℝ) 1 := hx.2 σ
    unfold Y
    split
    · rename_i h
      rw [mul_one]
      exact ⟨h.le,h₁.2.trans (le_add_of_nonneg_left ht.le)⟩
    · rename_i h
      rw [mul_zero,add_zero]
      exact ⟨h₁.1,le_of_not_gt h⟩
  have hu := hb D
  rw [hd] at hu
  have h₁ := threshold_transfer hz hn hm hx hy ht hi hs fun hg =>
    hr _ _ hg (hu.trans (add_le_add le_rfl (min_le_left ..)))
  rw [show t*M = ε/2 from div_mul_cancel₀ _ hM.ne',add_halves] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
