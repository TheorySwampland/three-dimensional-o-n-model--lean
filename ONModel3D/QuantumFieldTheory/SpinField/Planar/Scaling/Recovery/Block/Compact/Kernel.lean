module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Empirical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Moment

/-! # A mixture of product densities over a separating wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [IsProbabilityMeasure μ]
    {P Q : Ω × Ω → ℝ}

/-- The observation is the first argument and the wall sample is the second. -/
structure Channel (μ : Measure Ω) (P : Ω × Ω → ℝ) (C : ℝ) : Prop where
  continuous : Continuous P
  nonneg : ∀ q, 0 ≤ P q
  row : ∀ x, (∫ y, P (x,y) ∂μ) = 1
  column : ∀ y, (∫ x, P (x,y) ∂μ) = 1
  moment : Moment μ P C

def entry (P Q : Ω × Ω → ℝ) (w : (Ω × Ω) × Ω) :=
  P (w.1.1,w.2) * Q (w.1.2,w.2)

def mixture (μ : Measure Ω) (P Q : Ω × Ω → ℝ) (q : Ω × Ω) :=
  ∫ h, P (q.1,h) * Q (q.2,h) ∂μ

omit m [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] in
theorem continuous_entry (hp : Continuous P) (hq : Continuous Q) :
    Continuous (entry P Q) :=
  (hp.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
    (hq.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem continuous_mixture (hp : Continuous P) (hq : Continuous Q) :
    Continuous (mixture μ P Q) :=
  continuous_mean (continuous_entry hp hq)

omit [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    [IsProbabilityMeasure μ] in
theorem mixture_nonneg (hp : Channel μ P C) (hq : Channel μ Q C) (q : Ω × Ω) :
    0 ≤ mixture μ P Q q :=
  integral_nonneg fun _ => mul_nonneg (hp.nonneg _) (hq.nonneg _)

omit [T2Space Ω] in
theorem integrate_mixture (P Q : Ω × Ω → ℝ) (hp : Continuous P) (hq : Continuous Q) :
    (∫ q, mixture μ P Q q ∂μ.prod μ) =
      ∫ h, (∫ x, P (x,h) ∂μ) * (∫ y, Q (y,h) ∂μ) ∂μ := by
  have hi := compact_integrable (μ := (μ.prod μ).prod μ) (continuous_entry hp hq)
  unfold mixture
  rw [integral_integral_swap (f := fun q : Ω × Ω => fun h =>
    P (q.1,h) * Q (q.2,h)) hi]
  exact integral_congr_ae (.of_forall fun h =>
    integral_prod_mul (fun x => P (x,h)) (fun y => Q (y,h)))

omit [T2Space Ω] in
theorem integrate_left (hp : Continuous P) (hq : Channel μ Q C) :
    (∫ q, mixture μ P Q q ∂μ.prod μ) = ∫ q, P q ∂μ.prod μ := by
  rw [integrate_mixture _ _ hp hq.continuous,integral_prod_symm P (compact_integrable hp)]
  simp only [hq.column,mul_one]

omit [T2Space Ω] in
theorem integrate_right (hp : Channel μ P C) (hq : Continuous Q) :
    (∫ q, mixture μ P Q q ∂μ.prod μ) = ∫ q, Q q ∂μ.prod μ := by
  rw [integrate_mixture _ _ hp.continuous hq,integral_prod_symm Q (compact_integrable hq)]
  simp only [hp.column,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
