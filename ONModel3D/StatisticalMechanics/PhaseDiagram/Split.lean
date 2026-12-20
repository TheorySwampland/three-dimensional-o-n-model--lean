module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus

/-! Decompose a finite product of uniform spin laws along a finite embedding.
The outside values may always be represented by a full configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {I J T : Type}

def joinSpins (N : ℕ+) (e : I ⊕ J ≃ T) :
    ((I → Spin N) × (J → Spin N)) ≃ᵐ (T → Spin N) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ => Spin N)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Spin N) e)

@[simp] theorem joinSpins_left (e : I ⊕ J ≃ T) (η : I → Spin N) (ζ : J → Spin N) (i : I) :
    joinSpins N e (η,ζ) (e (.inl i)) = η i := by
  rw [joinSpins,MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[simp] theorem joinSpins_right (e : I ⊕ J ≃ T) (η : I → Spin N) (ζ : J → Spin N) (j : J) :
    joinSpins N e (η,ζ) (e (.inr j)) = ζ j := by
  rw [joinSpins,MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem joinSpins_preserving [Fintype I] [Fintype J] [Fintype T] (N : ℕ+) (e : I ⊕ J ≃ T) :
    MeasurePreserving (joinSpins N e) ((spinProduct N I).prod (spinProduct N J)) (spinProduct N T) :=
  (measurePreserving_piCongrLeft (fun _ => sphereLaw N) e).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J => sphereLaw N)).symm

theorem integral_joinSpins [Fintype I] [Fintype J] [Fintype T] (e : I ⊕ J ≃ T)
    {F : (T → Spin N) → ℝ} (hi : Integrable F (spinProduct N T)) :
    (∫ σ, F σ ∂spinProduct N T) =
      ∫ ζ, ∫ η, F (joinSpins N e (η,ζ)) ∂spinProduct N I ∂spinProduct N J := by
  have he := joinSpins_preserving N e
  rw [← he.integral_comp' F]
  exact integral_prod_symm (F ∘ joinSpins N e) (he.integrable_comp_of_integrable hi)

def overwrite (j : I ↪ T) (σ : T → Spin N) (η : I → Spin N) (t : T) : Spin N := by
  classical
  exact if h : t ∈ Set.range j then η h.choose else σ t

@[simp] theorem overwrite_at (j : I ↪ T) (σ : T → Spin N) (η : I → Spin N) (i : I) :
    overwrite j σ η (j i) = η i := by
  classical
  have h := Set.mem_range_self (f := j) i
  rw [overwrite,dite_eq_left h,j.injective h.choose_spec]

theorem overwrite_outside (j : I ↪ T) (σ : T → Spin N) (η : I → Spin N) {t : T}
    (h : t ∉ Set.range j) : overwrite j σ η t = σ t := by
  rw [overwrite,dite_eq_right h]

theorem integral_spinProduct_zero_of_overwrite [Fintype I] [Fintype T] (j : I ↪ T)
    {F : (T → Spin N) → ℝ} (hi : Integrable F (spinProduct N T))
    (hz : ∀ σ, (∫ η, F (overwrite j σ η) ∂spinProduct N I) = 0) :
    (∫ σ, F σ ∂spinProduct N T) = 0 := by
  classical
  let J := {t : T // t ∉ Set.range j}
  let e : I ⊕ J ≃ T :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range j))
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  have he (η : I → Spin N) (ζ : J → Spin N) :
      joinSpins N e (η,ζ) = overwrite j (joinSpins N e (fun _ => s,ζ)) η := by
    funext t
    obtain ⟨i | k,rfl⟩ := e.surjective t
    · rw [joinSpins_left,show e (.inl i) = j i from rfl,overwrite_at]
    · have hn : e (.inr k) ∉ Set.range j := k.property
      rw [overwrite_outside j _ _ hn,joinSpins_right,joinSpins_right]
  rw [integral_joinSpins e hi]
  have he' (ζ : J → Spin N) :
      (∫ η, F (joinSpins N e (η,ζ)) ∂spinProduct N I) = 0 := by
    refine Eq.trans ?_ (hz (joinSpins N e (fun _ => s,ζ)))
    exact integral_congr_ae (Eventually.of_forall fun η => congrArg F (he η ζ))
  simp only [he',integral_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
