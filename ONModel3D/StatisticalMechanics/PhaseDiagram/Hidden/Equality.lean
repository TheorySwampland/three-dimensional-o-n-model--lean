module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.AlignedLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Subtract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Bond
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Saturation

/-! The local identity of continuity/resample.md (4). A common
projection and the summed local variations give equality on each bond.
The comparison retains every continuous function of the projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Hidden

open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A stationary Gibbs replacement retaining all eventual linear
inequalities of the finite aligned updates. -/
structure Aligned (hij : i ≠ j) (β : ℝ) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    Prop where
  source : IsGibbsState β μ
  stationary : IsTranslationInvariant ν
  gibbs : IsGibbsState β ν
  projected : ν.toMeasure.map (pr i j) = μ.toMeasure.map (pr i j)
  retains : Retains hij β μ ν

theorem exists_aligned (hij : i ≠ j) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    ∃ ν, Aligned hij β μ ν := by
  obtain ⟨ν,hν,hgν,hp,hr⟩ := exists_retaining hij ht hg
  exact ⟨ν,hg,hν,hgν,hp,hr⟩

variable {hij : i ≠ j}

theorem Aligned.plane_le (h : Aligned hij β μ ν) (hβ : 0 ≤ β) (x y : Site)
    (H : C(Record i j,ℝ)) (hH : ∀ U, 0 ≤ H U) :
    (∫ σ, H (pr i j σ) * planePair i j x y σ ∂μ.toMeasure) ≤
      ∫ σ, H (pr i j σ) * planePair i j x y σ ∂ν.toMeasure := by
  have hc : Continuous (fun σ => H (pr i j σ) * planePair i j x y σ) :=
    (H.continuous.comp (continuous_pr i j)).mul (continuous_planePair i j x y)
  refine h.retains.lower _ hc _ ?_
  filter_upwards [eventually_ge_atTop ({x,y} : Finset Site)] with D hD
  exact integral_plane_le_alignedUpdate hij hβ h.source (hD (by simp : x ∈ ({x,y} : Finset Site)))
    (hD (by simp : y ∈ ({x,y} : Finset Site))) H hH

theorem Aligned.plane_eq_incident (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    {x : Site} {e : LatticeBond} (he : e ∈ incidentBonds {x}) (H : C(Record i j,ℝ)) :
    (∫ σ, H (pr i j σ) * planePair i j x (far x e) σ ∂μ.toMeasure) =
      ∫ σ, H (pr i j σ) * planePair i j x (far x e) σ ∂ν.toMeasure := by
  let w : C(Record i j,ℝ) := ⟨_,continuous_outerSquare x⟩
  have hw (U) : 0 ≤ w U := sq_nonneg _
  refine integral_eq_of_saturation (continuous_pr i j) (continuous_planePair i j x (far x e))
    w.continuous hw (ae_norm_pr_sq_pos h.source hN i j x) (ae_norm_pr_sq_pos h.gibbs hN i j x)
    (h.plane_le hβ.le x (far x e)) ?_ H
  exact (Finset.sum_eq_sum_iff_of_le (s := incidentBonds {x})
    (fun f _ => h.plane_le hβ.le x (far x f) w hw)).mp
      (radial_sum_eq hβ hij h.source h.gibbs h.projected x) e he

theorem Aligned.bond_eq (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (e : LatticeBond) (H : C(Record i j,ℝ)) :
    (∫ σ, weighted H (planeBond i j e) σ ∂μ.toMeasure) =
      ∫ σ, weighted H (planeBond i j e) σ ∂ν.toMeasure := by
  have he : e ∈ incidentBonds {e.1} := mem_incident.mpr (.inl (Finset.mem_singleton_self _))
  have ht : far e.1 e = target e := ite_eq_left rfl
  simp only [weighted_apply,planeBond_apply]
  simpa only [ht] using h.plane_eq_incident hN hβ he H

theorem exists_projected_bond_eq (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    ∃ ν, Aligned hij β μ ν ∧ ∀ (e : LatticeBond) (H : C(Record i j,ℝ)),
      (∫ σ, weighted H (planeBond i j e) σ ∂μ.toMeasure) =
        ∫ σ, weighted H (planeBond i j e) σ ∂ν.toMeasure := by
  obtain ⟨ν,h⟩ := exists_aligned hij ht hg
  exact ⟨ν,h,h.bond_eq hN hβ⟩

end Hidden

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
