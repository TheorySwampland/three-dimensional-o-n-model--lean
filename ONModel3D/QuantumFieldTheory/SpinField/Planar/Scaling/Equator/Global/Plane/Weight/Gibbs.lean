module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Compare
public import ONModel3D.StatisticalMechanics.GibbsLimit

/-! An angle shift in the Gibbs state, using the single-site renewal law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram
open Stiffness.Decouple
open scoped InnerProductSpace
open Angle (turn step step_pos)
open Function (update)

variable {ν : State} {β : ℝ}

theorem spin_bound (u : Spin 2) : ‖u.val‖ ≤ 1 := (norm_eq_of_mem_sphere _).le

theorem odds_compare (β : ℝ) (x : Site) (u : Spin 2) (σ : SpinConfiguration 2) (t : ℝ) :
    odds β x u σ ≤ exp (factor β * |t|) * odds β x (turn t u) σ := by
  have h : Change x t (fun y => (update σ x u y).val) (fun y => (update σ x (turn t u) y).val) := by
    refine ⟨fun _ => spin_bound _,fun _ => spin_bound _,?_,?_⟩
    · intro y hy
      simp only [Function.update_of_ne hy]
    intro y
    by_cases hy : y = x
    · subst y
      rw [Function.update_self,Function.update_self,norm_sub_rev]
      exact Angle.norm_sub u t
    simp only [Function.update_of_ne hy,sub_self,norm_zero]
    positivity
  rw [odds,odds,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.compare β (incidentBonds {x})) (total_pos β x σ).le

theorem gibbs (hν : IsGibbsState β ν) (x : Site) : Comparison ν x β := by
  have hw := integrable_prod (ν := ν) (continuous_odds (N := 2) β x)
  have hn (z : Spin 2 × SpinConfiguration 2) := (odds_pos β x z.1 z.2).le
  have hf := (continuous_replace (N := 2) x).measurable
  refine comparison hw hn hf (event hw hn hf (map_renewal hν x).symm) ?_
  intro t
  let g := (turn t).prodCongr (Homeomorph.refl (SpinConfiguration 2))
  refine ⟨g,(Angle.preserved t).prod (MeasurePreserving.id _),g.measurableEmbedding,?_,
    fun z => odds_compare β x z.1 z.2 t⟩
  intro z
  change update z.2 x (turn t z.1) = move x t (update z.2 x z.1)
  rw [move,Function.update_self,Function.update_idem]

theorem infinite (hν : IsFreeBoundaryState β ν) (x : Site) : Comparison ν x β :=
  gibbs (free_isGibbs hν) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight
end
