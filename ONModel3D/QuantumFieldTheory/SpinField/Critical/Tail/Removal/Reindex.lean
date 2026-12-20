module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal.TwoLayers
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Reflection

/-! Reindex the ordinary update by the mirror between layers 0 and 1.
This is the reflection version of StatisticalMechanics.Translation.
Only the normal bonds reverse their orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal

open MeasureTheory StatisticalMechanics
open Layer
open scoped ENNReal NNReal Topology InnerProductSpace

variable {N : ℕ+}

def mirror (N : ℕ+) : C(SpinConfiguration N, SpinConfiguration N) :=
  ⟨fun σ => σ ∘ reflectSite, continuous_pi fun x => continuous_apply (reflectSite x)⟩

def reflected (Λ : Finset Site) : Finset Site :=
  Λ.map ⟨reflectSite,reflectSite_involutive.injective⟩

theorem mem_reflected (Λ : Finset Site) (x : Site) :
    reflectSite x ∈ reflected Λ ↔ x ∈ Λ :=
  Finset.mem_map' ⟨reflectSite,reflectSite_involutive.injective⟩

theorem reflected_twice (Λ : Finset Site) : reflected (reflected Λ) = Λ := by
  ext x
  simpa only [reflectSite_involutive x,mem_reflected] using
    (mem_reflected (reflected Λ) (reflectSite x))

def mirrorEdge (b : Site × Fin 3) : Site × Fin 3 :=
  (if b.2 = 0 then reflectSite (target b) else reflectSite b.1,b.2)

theorem target_mirrorEdge (b : Site × Fin 3) :
    target (mirrorEdge b) =
      if b.2 = 0 then reflectSite b.1 else reflectSite (target b) := by
  rcases b with ⟨x,d⟩
  funext i
  by_cases hd : d = 0
  · subst d
    by_cases hi : i = 0
    · subst i
      simp [target,mirrorEdge]
      omega
    · simp [target,mirrorEdge,reflectSite_of_ne _ hi,hi]
  · by_cases hi : i = 0
    · subst i
      simp [target,mirrorEdge,hd,Ne.symm hd]
    · simp [target,mirrorEdge,hd,reflectSite_of_ne _ hi]

theorem mirrorEdge_twice (b : Site × Fin 3) : mirrorEdge (mirrorEdge b) = b := by
  apply Prod.ext
  · change (if b.2 = 0 then reflectSite (target (mirrorEdge b))
      else reflectSite (mirrorEdge b).1) = b.1
    rw [target_mirrorEdge]
    by_cases h : b.2 = 0 <;> simp [h,mirrorEdge,reflectSite_involutive _]
  · rfl

theorem mirrorEdge_mem (Λ : Finset Site) (b : Site × Fin 3) :
    mirrorEdge b ∈ incidentBonds (reflected Λ) ↔ b ∈ incidentBonds Λ := by
  rw [mem_incident,mem_incident,target_mirrorEdge]
  by_cases h : b.2 = 0
  · simp only [mirrorEdge,h,ite_true,mem_reflected,or_comm]
  · simp only [mirrorEdge,ite_eq_right h,mem_reflected]

theorem mirror_energy (Λ : Finset Site) (σ : SpinConfiguration N) :
    ∑ b ∈ incidentBonds Λ, ⟪(mirror N σ b.1).val,(mirror N σ (target b)).val⟫_ℝ =
      ∑ b ∈ incidentBonds (reflected Λ), ⟪(σ b.1).val,(σ (target b)).val⟫_ℝ := by
  refine Finset.sum_bij' (fun b _ => mirrorEdge b) (fun b _ => mirrorEdge b)
    (fun b hb => (mirrorEdge_mem Λ b).mpr hb) ?_
    (fun _ _ => mirrorEdge_twice _) (fun _ _ => mirrorEdge_twice _) ?_
  · intro b hb
    simpa only [reflected_twice] using (mirrorEdge_mem (reflected Λ) b).mpr hb
  · intro b _
    rw [target_mirrorEdge]
    by_cases h : b.2 = 0
    · rw [ite_eq_left h]
      change _ = ⟪(σ (if b.2 = 0 then reflectSite (target b) else reflectSite b.1)).val,_⟫_ℝ
      rw [ite_eq_left h,real_inner_comm]
      rfl
    · simp only [mirrorEdge,ite_eq_right h]
      rfl

def reflectIndex (Λ : Finset Site) : ↥Λ ≃ ↥(reflected Λ) :=
  Finset.equivMap ⟨reflectSite,reflectSite_involutive.injective⟩ Λ

def reflectPattern (N : ℕ+) (Λ : Finset Site) :
    Pattern N Λ ≃ᵐ Pattern N (reflected Λ) :=
  MeasurableEquiv.piCongrLeft (fun _ => Spin N) (reflectIndex Λ)

theorem mirror_fill (Λ : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    mirror N (fillRegion (reflected Λ) σ (reflectPattern N Λ η)) =
      fillRegion Λ (mirror N σ) η := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [mirror,ContinuousMap.coe_mk,Function.comp_apply,fillRegion,
      dite_eq_left ((mem_reflected Λ x).mpr hx),dite_eq_left hx]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spin N)
      (reflectIndex Λ) η ⟨x,hx⟩
  · simp [mirror,fillRegion,mem_reflected,hx]

theorem integral_reflectPattern (Λ : Finset Site) (F : Pattern N (reflected Λ) → ℝ) :
    (∫ η, F (reflectPattern N Λ η) ∂reference N Λ) =
      ∫ η, F η ∂reference N (reflected Λ) := by
  have hm : MeasurePreserving (reflectPattern N Λ) (reference N Λ) (reference N (reflected Λ)) :=
    measurePreserving_piCongrLeft (fun _ => sphereLaw N) (reflectIndex Λ)
  exact hm.integral_comp' F

theorem mirror_weight (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    weight β (reflected Λ) (fun x => (σ x).val) (reflectPattern N Λ η) =
      weight β Λ (fun x => (mirror N σ x).val) η := by
  rw [weight_fill,weight_fill,← mirror_fill]
  exact congrArg (fun z => Real.exp (β*z)) (mirror_energy Λ _).symm

theorem resample_mirror (β : ℝ) (Λ : Finset Site) (F : Test N) (σ : SpinConfiguration N) :
    resample β Λ F (mirror N σ) = resample β (reflected Λ) (F.comp (mirror N)) σ := by
  unfold resample finiteExpectation
  dsimp only
  rw [← integral_reflectPattern Λ,← integral_reflectPattern Λ
    (weight β (reflected Λ) (fun x => (σ x).val))]
  simp only [ContinuousMap.comp_apply,mirror_fill,mirror_weight]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal
end
