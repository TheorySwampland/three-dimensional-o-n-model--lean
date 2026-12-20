module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TwoPoint

/-! The two-point function of a stationary pure state tends to the squared
length of its magnetization along the cofinite filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

def originCoordinate (i : Fin N) : C(Pattern N {0},ℝ) :=
  ⟨fun η => (η ⟨0,Finset.mem_singleton_self 0⟩).val i,
    (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp
      (continuous_subtypeVal.comp (continuous_apply (⟨0,Finset.mem_singleton_self 0⟩ :
        ↥({0} : Finset Site))))⟩

theorem lag_coordinate (ht : IsTranslationInvariant ν) (i : Fin N) (a : Site) :
    lagCovariance ν (observe (originCoordinate i)) (observe (originCoordinate i)) a =
      (∫ σ, (σ 0).val i * (σ a).val i ∂ν.toMeasure) - (magnetization ν i)^2 := by
  have h := integral_translate a ν (observe (originCoordinate i)).continuous
  rw [(translationInvariant_iff _).mp ht a] at h
  have he (σ : SpinConfiguration N) :
      observe (originCoordinate i) (shift a σ) = (σ a).val i := by
    change (σ (a+0)).val i = _
    rw [add_zero]
  rw [lagCovariance,← h,readings,sq,magnetization_apply]
  simp only [he]
  rfl

theorem sum_lag_coordinate (ht : IsTranslationInvariant ν) (a : Site) :
    ∑ i : Fin N, lagCovariance ν (observe (originCoordinate i)) (observe (originCoordinate i)) a =
      spinTwoPoint ν a - ‖magnetization ν‖ ^ 2 := by
  have hi (i : Fin N) :
      Integrable (fun σ => (σ 0).val i * (σ a).val i) ν.toMeasure := by
    have hc (x) := (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp (continuous_spin N x)
    exact ((hc 0).mul (hc a)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (v w : SpinSpace N) : ⟪v,w⟫_ℝ = ∑ i, v i * w i := by
    rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp
  rw [← real_inner_self_eq_norm_sq]
  simp only [lag_coordinate ht,Finset.sum_sub_distrib,← integral_finsetSum _ (fun i _ => hi i),
    spinTwoPoint,he,sq]

theorem tendsto_spinTwoPoint_of_pure (ht : IsTranslationInvariant ν)
    (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν) :
    Tendsto (spinTwoPoint ν) cofinite (𝓝 (‖magnetization ν‖^2)) := by
  have h := tendsto_finsetSum Finset.univ fun (i : Fin N) _ =>
    tendsto_lagCovariance_of_pure hp hg (observe (originCoordinate i)) (originCoordinate i)
  simp only [sum_lag_coordinate ht,Finset.sum_const_zero] at h
  have ht' := h.add_const (‖magnetization ν‖^2)
  rw [zero_add] at ht'
  exact ht'.congr' (Eventually.of_forall fun a => sub_add_cancel (spinTwoPoint ν a) _)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
