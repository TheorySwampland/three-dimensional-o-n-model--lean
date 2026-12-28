module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Outer

/-! The parent update and the subwindow restriction act on both
densities at once. This gives the same integrated error for an inner wall
as for the trial means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Exterior LayerBridge.Surface

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {A C D T : Finset Site}
    {g : SpinConfiguration 2 → Fin 2 → ℝ}

private theorem average_model (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C T : Finset Site) (hg : ∀ i, Continuous fun τ => g τ i)
    (σ : SpinConfiguration 2) (x : Pattern 2 C) :
    model β μ D C (average β T g σ) x =
      ∫ τ, model β μ D C (g τ) x ∂(updateLaw β T σ).toMeasure := by
  let π := (updateLaw β T σ).toMeasure
  have hi (i : Fin 2) : Integrable (fun τ => wire β μ D C x i * g τ i) π :=
    ((hg i).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  unfold model
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi i),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul, average, π]

private theorem tower_channel (hμ : ResamplesWindow β A μ) (hA : A ⊆ D) (hD : D ⊆ T)
    (σ : SpinConfiguration 2) {f : Pattern 2 A → ℝ} (hf : Continuous f) :
    (∫ x, f x * channel β μ T A σ x ∂base μ A) =
      ∫ τ, ∫ x, f x * channel β μ D A τ x ∂base μ A ∂(updateLaw β T σ).toMeasure := by
  simp_rw [integral_channel hμ (hA.trans hD) σ hf, integral_channel hμ hA _ hf]
  exact (updates_kernel β hD σ).integral ((hf.comp (continuous_read _)).integrable_of_hasCompactSupport
    (.of_compactSpace _))

private theorem tower_model (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D A T : Finset Site) (hg : ∀ i, Continuous fun τ => g τ i)
    (σ : SpinConfiguration 2) {f : Pattern 2 A → ℝ} (hf : Continuous f) :
    (∫ x, f x * model β μ D A (average β T g σ) x ∂base μ A) =
      ∫ τ, ∫ x, f x * model β μ D A (g τ) x ∂base μ A ∂(updateLaw β T σ).toMeasure := by
  let H (τ : SpinConfiguration 2) (x : Pattern 2 A) := f x * model β μ D A (g τ) x
  have hc : Continuous H.uncurry := (hf.comp continuous_snd).mul (joint_model β μ D A hg)
  change _ = ∫ τ, ∫ x, H τ x ∂base μ A ∂(updateLaw β T σ).toMeasure
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp_rw [H, integral_const_mul, average_model β μ D A T hg]

/-- One projection suppresses the intermediate exterior and keeps just
the chosen inner wall. The error is averaged in the parent Gibbs kernel. -/
theorem outer_loss (hμ : InRegion β D μ) (hA : A ⊆ C) (hC : C ⊆ D) (hD : D ⊆ T)
    (hg : ∀ i, Continuous fun τ => g τ i) (σ : SpinConfiguration 2)
    (ha : ∀ x, 0 < model β μ D A (average β T g σ) x)
    (hc : ∀ τ x, 0 ≤ model β μ D C (g τ) x) :
    loss (base μ A) (channel β μ T A σ) (model β μ D A (average β T g σ)) ≤
      budget β μ T D C g σ := by
  let π := (updateLaw β T σ).toMeasure
  let p := Finset.restrict₂ (π := fun _ => Spin 2) hA
  let k (y : SpinConfiguration 2 × Pattern 2 C) := channel β μ D C y.1 y.2
  let r (y : SpinConfiguration 2 × Pattern 2 C) := model β μ D C (g y.1) y.2
  have hp : Continuous p := Finset.continuous_restrict₂ hA
  have hk : Continuous k := continuous_ratio β D C μ
  have hr : Continuous r := joint_model β μ D C hg
  have e : budget β μ T D C g σ = loss (π.prod (base μ C)) k r :=
    (integral_prod _ (((hk.sqrt.sub hr.sqrt).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _))).symm
  rw [e]
  refine loss_project (p := fun y => p y.2) (hp.comp continuous_snd) hk hr
    (fun y => (channel_pos _ _ _ _ _ _).le) (fun y => hc _ _)
    (continuous_channel _ _ _ _ _) (continuous_model _ _ _ _ _)
    (channel_pos _ _ _ _ _) ha ?_ ?_
  · intro f hf
    have hf' : Continuous fun y : SpinConfiguration 2 × Pattern 2 C => f (p y.2) * k y :=
      ((hf.comp hp).comp continuous_snd).mul hk
    rw [integral_prod _ (hf'.integrable_of_hasCompactSupport (.of_compactSpace _)),
      tower_channel (hμ _ (hA.trans hC)).window (hA.trans hC) hD σ hf]
    apply integral_congr_ae
    refine ae_of_all _ fun τ => ?_
    change (∫ x, f x * channel β μ D A τ x ∂base μ A) =
      ∫ x, f (p x) * channel β μ D C τ x ∂base μ C
    have hf'' : Continuous fun x => f (p x) := hf.comp hp
    rw [integral_channel (hμ _ (hA.trans hC)).window (hA.trans hC) τ hf,
      integral_channel (hμ _ hC).window hC τ hf'']
    rfl
  · intro f hf
    have hf' : Continuous fun y : SpinConfiguration 2 × Pattern 2 C => f (p y.2) * r y :=
      ((hf.comp hp).comp continuous_snd).mul hr
    rw [integral_prod _ (hf'.integrable_of_hasCompactSupport (.of_compactSpace _)),
      tower_model β μ D A T hg σ hf]
    exact integral_congr_ae (ae_of_all _ fun τ => model_project hμ hA hC (g τ) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
