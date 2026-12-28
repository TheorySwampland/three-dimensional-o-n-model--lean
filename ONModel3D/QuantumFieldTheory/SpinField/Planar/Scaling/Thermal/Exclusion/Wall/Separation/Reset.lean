module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replica

/-! If products of all one-sided readings factor after conditioning,
redrawing one side preserves the entire joint law. The rectangle
argument works on infinite spin tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory StatisticalMechanics
open CenterPlane (observed)

variable {A B D : Set Site} {X Y : Reading}

def Resets (A D : Set Site) : Prop :=
  ∀ X : Reading, Valid X → (∫ σ, X σ ∂vacuum) = ∫ σ, average A D X σ ∂vacuum

private def capture (A : Set Site) (ξ σ : Spin) := paste A (σ,ξ)

private theorem capture_measurable (A : Set Site) (ξ : Spin) : Measurable (capture A ξ) :=
  (paste_measurable A).comp (measurable_id.prodMk measurable_const)

private theorem capture_depends (A : Set Site) (ξ : Spin) : DependsOn (capture A ξ) A :=
  dependsOn_keep A ξ

private theorem paste_capture (h : ∀ x, x ∈ A ∨ x ∈ B) (ξ σ τ : Spin) :
    paste A (capture A ξ σ,capture B ξ τ) = paste A (σ,τ) := by
  classical
  funext x
  by_cases ha : x ∈ A
  · simp [capture,paste,keep,ha]
  simp [capture,paste,keep,ha,(h x).resolve_left ha]

private theorem rectangle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → Spin} (hx : Measurable X) (hy : Measurable Y)
    {s t : Set Spin} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ.map (fun x => (X x,Y x))).real (s ×ˢ t) =
      ∫ x, (X ⁻¹' s).indicator (fun _ => (1:ℝ)) x *
        (Y ⁻¹' t).indicator (fun _ => (1:ℝ)) x ∂μ := by
  rw [map_measureReal_apply (hx.prodMk hy) (hs.prod ht),
    ← integral_indicator_one ((hx.prodMk hy) (hs.prod ht))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h₁ : X x ∈ s <;> by_cases h₂ : Y x ∈ t <;> simp [h₁,h₂]

private theorem joint_pair (D : Set Site) (hx : Valid X) (hy : Valid Y) :
    (∫ z, X z.1 * Y z.2 ∂jointDraw D) =
      ∫ σ, X σ * predictOld D Y σ ∂vacuum := by
  have hi : Integrable (fun z => X z.1 * Y z.2) (jointDraw D) := by
    refine .of_bound ((hx.1.comp measurable_fst).mul
      (hy.1.comp measurable_snd)).aestronglyMeasurable 1 (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hy.abs _)).trans (hx.abs _)
  refine (Measure.integral_compProd hi).trans ?_
  exact integral_congr_ae (.of_forall fun σ => integral_const_mul (μ := redraw D σ) (X σ) Y)

theorem Resets.of_products (h : ∀ x, x ∈ A ∨ x ∈ B)
    (hp : ∀ X Y : Reading, Valid X → Valid Y → DependsOn X A → DependsOn Y B →
      (∫ σ, X σ * Y σ ∂vacuum) = ∫ σ, X σ * predictOld D Y σ ∂vacuum) :
    Resets A D := by
  obtain ⟨ξ⟩ := nonempty_of_isProbabilityMeasure vacuum
  let a := capture A ξ
  let b := capture B ξ
  have ha : Measurable a := capture_measurable _ _
  have hb : Measurable b := capture_measurable _ _
  let F := fun σ => (a σ,b σ)
  let G := fun z : Spin × Spin => (a z.1,b z.2)
  have hf : Measurable F := ha.prodMk hb
  have hg : Measurable G := (ha.comp measurable_fst).prodMk (hb.comp measurable_snd)
  have hh : vacuum.map F = (jointDraw D).map G := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    unfold F G
    rw [rectangle ha hb hs ht,rectangle (X := fun z : Spin × Spin => a z.1) (Y := fun z => b z.2)
      (ha.comp measurable_fst) (hb.comp measurable_snd) hs ht]
    have hv : Valid (fun _ => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
    have h₁ := hv.mask (ha hs)
    have h₂ := hv.mask (hb ht)
    refine (hp _ _ h₁ h₂ ?_ ?_).trans (joint_pair D h₁ h₂).symm
    · intro σ τ he
      have he' : a σ = a τ := capture_depends A ξ he
      exact congrArg (s.indicator (fun _ => (1:ℝ))) he'
    · intro σ τ he
      have he' : b σ = b τ := capture_depends B ξ he
      exact congrArg (t.indicator (fun _ => (1:ℝ))) he'
  have hu : paste A ∘ F = id := by
    funext σ
    rw [Function.comp_apply]
    change paste A (capture A ξ σ,capture B ξ σ) = σ
    rw [paste_capture h]
    classical
    funext x
    simp [paste,keep]
  have hv : paste A ∘ G = paste A := funext fun z => paste_capture h ξ _ _
  have hz := congrArg (Measure.map (paste A)) hh
  rw [Measure.map_map (paste_measurable _) hf,Measure.map_map (paste_measurable _) hg,
    hu,hv,Measure.map_id] at hz
  intro X hx
  exact (congrArg (fun μ => ∫ σ, X σ ∂μ) hz).trans (integral_resample vacuum A D hx)

theorem Resets.of_given (h : ∀ x, x ∈ A ∨ x ∈ B)
    (hp : ∀ Y : Reading, Valid Y → DependsOn Y B →
      vacuum[Y | observed 2 A] =ᵐ[vacuum] vacuum[Y | observed 2 D]) :
    Resets A D := by
  refine Resets.of_products h fun X Y hx hy hd he => ?_
  have ht := (predictOld_eq A hy).symm.trans ((hp Y hy he).trans (predictOld_eq D hy))
  simp_rw [mul_comm (X _)]
  exact (inner_predict hy hx hd).symm.trans
    (integral_congr_ae (ht.mono fun _ h' => congrArg (· * _) h'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
