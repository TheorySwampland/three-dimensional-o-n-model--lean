module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Support

/-!
# Mixed lattice values from the reference words

At the common physical comparison radius the errors made by replacing
individual slots tend to zero in prediction. Apply the product comparison
before taking the limit of the reference word on the original mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

open NonGaussian (betaChi)
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C H ρ : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)}
    {n : ℕ} {x : ℕ → Fin n → Site} {y : Config 2 n} {a : ℕ → Spacing} {p : ℕ → ℕ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- A reference of either species has bounded prediction at a fixed
positive physical radius. -/
theorem eventually_bounded_reference (hD : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C) (hspin : SpinPrediction z)
    (ha : Vanishing a) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ))
    (l : Fin 2 ⊕ Tensor) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ k in atTop,
      prediction (reading Δ B z D (a k) k (referenceSlot l)) (p k) ≤ E := by
  cases l with
  | inl i =>
    obtain ⟨E, hE, hb⟩ := hspin a p ρ ha hρ hp
    exact ⟨E, hE, hb.mono fun _ hk => hk i⟩
  | inr A => exact hD.eventually_bounded_referenceTensor hε hf ha A hρ hp

/-- Signed multiples, including zero coefficients, remain bounded. -/
private theorem bounded_multiple (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hspin : SpinPrediction z)
    (ha : Vanishing a) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ))
    (l : Fin 2 ⊕ Tensor) (c : ℝ) :
    ∃ E : ℝ, ∀ᶠ k in atTop,
      prediction (c • reading Δ B z D (a k) k (referenceSlot l)) (p k) ≤ E := by
  obtain ⟨E, _, hb⟩ := eventually_bounded_reference hD hε hf hspin ha hρ hp l
  refine ⟨|c| * E, ?_⟩
  filter_upwards [hb] with k hk
  rw [prediction_smul]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

/-- Every allowed reading has a bounded prediction in physical units,
even if its leading coefficient vanishes. -/
theorem eventually_bounded_reading (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hspin : SpinPrediction z) (ha : Vanishing a) {s : Slot} (hal : Allowed D a s)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ k in atTop, prediction (reading Δ B z D (a k) k s) (p k) ≤ E := by
  obtain ⟨E, hb⟩ := bounded_multiple hD hε hf hspin ha hρ hp
    (continuumLabel (label s)) (coefficient D s)
  have he := hD.tendsto_reading_sub_reference hε hf hs ha hal hρ hp
  refine ⟨1 + |E|, by positivity, ?_⟩
  filter_upwards [hb, he.eventually_le_const one_pos] with k hk hk'
  have hy := (reading_bounded Δ B z (a k) k
    (allowed_referenceSlot D a (continuumLabel (label s)))).smul (coefficient D s)
  have hx := reading_bounded Δ B z (a k) k hal
  have hm := prediction_add_le (hx.sub hy) hy (p k)
  rw [sub_add_cancel] at hm
  exact hm.trans (add_le_add hk' (hk.trans (le_abs_self _)))

/-- Replace every slot of a separated word, using its own width and its
own signed coefficient in the common calibration. -/
theorem ReferenceValue.word_limit (hv : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hspin : SpinPrediction z) (ha : Vanishing a) (hw : BoxComparison ν a)
    {s : Fin n → Slot} (hal : ∀ i, Allowed D a (s i)) (hy : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => word ν Δ B z D (a k) k s (x k)) atTop
      (𝓝 ((∏ i, coefficient D (s i)) * correlations G n (label ∘ s) y)) := by
  let u := continuumLabel ∘ (label ∘ s)
  let X := fun k i => reading Δ B z D (a k) k (s i)
  let Y := fun k i =>
    coefficient D (s i) • reading Δ B z D (a k) k (referenceSlot (u i))
  obtain ⟨ρ, hρ, p, C', _, hp, hb⟩ := hw n x y hy hx
  have hu : ∀ i, Allowed D a ((referenceSlot ∘ u) i) :=
    fun i => allowed_referenceSlot D a (u i)
  have hy' : ∀ᶠ k in atTop, ∀ i, DependsOn (Y k i) (box (p k) : Set Site) := by
    filter_upwards [eventually_reading_supported Δ B z ha hu hρ hp] with k hk i σ τ hστ
    change coefficient D (s i) • reading Δ B z D (a k) k ((referenceSlot ∘ u) i) σ = _
    rw [hk i hστ]
    rfl
  have ht := (hv.on_mesh hν hS h ha u hy hx).const_mul (∏ i, coefficient D (s i))
  refine Replacement.transfer (x := x) (X := X) (Y := Y) (C := C') (p := p) hb
    (fun k i => reading_bounded Δ B z (a k) k (hal i))
    (fun k i => (reading_bounded Δ B z (a k) k (hu i)).smul _)
    (eventually_reading_supported Δ B z ha hal hρ hp) hy'
    (fun i => bounded_multiple hD hε hf hspin ha hρ hp (u i) (coefficient D (s i)))
    (fun i => hD.tendsto_reading_sub_reference hε hf hs ha (hal i) hρ hp) ?_
  apply ht.congr
  intro k
  simp only [word, boxWord, Y, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Finset.prod_mul_distrib, integral_const_mul]

/-- Basic values at all orders follow from one reference-word construction.
The same proof of the value limit applies to every allowed schedule. -/
theorem ReferenceValue.basicValue (hv : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hspin : SpinPrediction z) (hw : WallComparison ν) : BasicValue ν Δ B z D (correlations G) :=
  fun _ ha _ _ hal _ _ _ hy hx =>
    hv.word_limit hν hS h hD hε hf hs hspin ha (boxComparison hν hw ha) hal hy hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
