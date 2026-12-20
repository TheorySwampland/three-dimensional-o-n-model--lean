module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall
import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus

/-! Constant boundary conditions respect every site bijection preserving
nearest-neighbour bonds and the finite region. Edges may reverse their
orientation, so the reindexing first checks uniqueness of the positively
oriented representative of each unordered bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall

open MeasureTheory
open scoped InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {θ : Site → Site} {Λ : Finset Site}

def restrictSite (hi : Function.Bijective θ) (hs : Stable θ Λ) : ↥Λ ≃ ↥Λ :=
  Equiv.subtypeEquiv (Equiv.ofBijective θ hi) fun x => (hs x).symm

theorem restrictSite_apply (hi : Function.Bijective θ) (hs : Stable θ Λ) (x : ↥Λ) :
    (restrictSite hi hs x).val = θ x.val := rfl

theorem fill_comp (s : Spin N) (hi : Function.Bijective θ) (hs : Stable θ Λ)
    (ω : Pattern N Λ) :
    fill s Λ (ω ∘ restrictSite hi hs) = fill s Λ ω ∘ θ := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [fill,fillRegion,Function.comp_apply,dite_eq_left hx,dite_eq_left ((hs x).mpr hx)]
    rfl
  · simp only [fill,fillRegion,Function.comp_apply,dite_eq_right hx,
      dite_eq_right (mt (hs x).mp hx)]

private theorem bond_unique {e d : LatticeBond}
    (h : (e.1 = d.1 ∧ target e = target d) ∨ (e.1 = target d ∧ target e = d.1)) :
    e = d := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine Prod.ext h₁ ?_
    by_contra hn
    have he := congrFun h₂ e.2
    simp [target,h₁,hn] at he
  · have he := congrFun h₂ e.2
    rw [target,h₁,target] at he
    simp only [Pi.add_apply,Pi.single_apply] at he
    split_ifs at he <;> omega

private theorem mappedBond_injective {d : LatticeBond → LatticeBond}
    (hi : Function.Injective θ)
    (hd : ∀ e : LatticeBond,
      (θ e.1 = (d e).1 ∧ θ (target e) = target (d e)) ∨
      (θ e.1 = target (d e) ∧ θ (target e) = (d e).1)) : Function.Injective d := by
  intro e b he
  have h := hd e
  rw [he] at h
  apply bond_unique
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hd b with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · exact .inl ⟨hi (h₁.trans h₃.symm),hi (h₂.trans h₄.symm)⟩
  · exact .inr ⟨hi (h₁.trans h₄.symm),hi (h₂.trans h₃.symm)⟩
  · exact .inr ⟨hi (h₁.trans h₄.symm),hi (h₂.trans h₃.symm)⟩
  · exact .inl ⟨hi (h₁.trans h₃.symm),hi (h₂.trans h₄.symm)⟩

theorem incident_energy_comp (hb : MapsBonds θ) (hi : Function.Bijective θ) (hs : Stable θ Λ)
    (σ : SpinConfiguration N) :
    Pressure.energy N (incidentBonds Λ) (σ ∘ θ) = Pressure.energy N (incidentBonds Λ) σ := by
  choose d hd using hb
  have hj := mappedBond_injective hi.1 hd
  have hmem (e : LatticeBond) (he : e ∈ incidentBonds Λ) : d e ∈ incidentBonds Λ := by
    have h := (mem_incident.mp he).imp (hs e.1).mpr (hs (target e)).mpr
    apply mem_incident.mpr
    rcases hd e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rwa [h₁,h₂] at h
    · rw [h₁,h₂] at h
      exact h.symm
  have hperm : (incidentBonds Λ).image d = incidentBonds Λ :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmem)
      (Finset.card_image_of_injective _ hj).ge
  rw [Pressure.energy_apply,Pressure.energy_apply]
  calc
    _ = ∑ e ∈ incidentBonds Λ, bondValue N (d e) σ := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [bondValue_apply,Function.comp_apply]
      rcases hd e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁,h₂]
      · rw [h₁,h₂,real_inner_comm]
    _ = ∑ e ∈ (incidentBonds Λ).image d, bondValue N e σ := by rw [Finset.sum_image hj.injOn]
    _ = _ := by rw [hperm]

theorem energy_comp (s : Spin N) (hb : MapsBonds θ) (hi : Function.Bijective θ)
    (hs : Stable θ Λ) (ω : Pattern N Λ) :
    energy s Λ (ω ∘ restrictSite hi hs) = energy s Λ ω := by
  rw [energy,fill_comp,incident_energy_comp hb hi hs,energy]

theorem integral_comp_updateLaw (β : ℝ) (s : Spin N) (hb : MapsBonds θ)
    (hi : Function.Bijective θ) (hs : Stable θ Λ) (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, F (σ ∘ θ) ∂(updateLaw β Λ (fun _ => s)).toMeasure) =
      ∫ σ, F σ ∂(updateLaw β Λ (fun _ => s)).toMeasure := by
  let G : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => F (σ ∘ θ),F.continuous.comp (continuous_pi fun x => continuous_apply (θ x))⟩
  change (∫ σ, G σ ∂(updateLaw β Λ (fun _ => s)).toMeasure) = _
  rw [integral_updateLaw,integral_updateLaw,resample,resample,finiteExpectation,finiteExpectation]
  dsimp only
  apply congrArg (· / Pressure.Z β Λ (fun _ => s))
  refine Eq.trans ?_ (integral_spinProduct_reindex (restrictSite hi hs)
    (fun ω : Pattern N Λ => F (fill s Λ ω) * weight β Λ (fun _ => s.val) ω))
  apply integral_congr_ae
  filter_upwards with ω
  have hw (η : Pattern N Λ) : weight β Λ (fun _ => s.val) η = Real.exp (β * energy s Λ η) :=
    Pressure.weight_energy β Λ (fun _ => s) η
  rw [hw,hw,fill_comp,energy_comp s hb hi hs]
  rfl

theorem measurePreserving_updateLaw (β : ℝ) (s : Spin N) (hb : MapsBonds θ)
    (hi : Function.Bijective θ) (hs : Stable θ Λ) :
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ θ)
      (updateLaw β Λ (fun _ => s)).toMeasure (updateLaw β Λ (fun _ => s)).toMeasure := by
  have hc : Continuous (fun σ : SpinConfiguration N => σ ∘ θ) :=
    continuous_pi fun x => continuous_apply (θ x)
  refine ⟨hc.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_⟩
  rw [integral_map hc.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  exact integral_comp_updateLaw β s hb hi hs F.toContinuousMap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall
end
