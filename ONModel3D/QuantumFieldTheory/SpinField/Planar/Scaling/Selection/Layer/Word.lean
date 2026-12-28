module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Word

/-! Identify the limiting word coefficients on both layers from the same real sample readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Asymptotics Filter Module Reference Residue Letter MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor)
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Classical Topology

variable {ι A X : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {I σ : Type*}
    {b : Basis ι ℝ X} {D : Detector A X} {k : ℕ} {K : Channel k A}
    {l : Filter σ} {q : σ → I → Letters A} {u v : Reference.Expansion σ A X}
    {p : Letter.Pattern A → MvPowerSeries ι ℝ} {L : (ι →₀ ℕ) → σ → (I → ℝ) →ₗ[ℝ] ℝ}

def detectorWords (D : Detector A X) (p : Letter.Pattern A → MvPowerSeries ι ℝ)
    (x : ↥D.sites → A) := complexSeries ι (p ⟨D.sites,x⟩)

/-- Real coefficients on a fixed support computed by the common linear readings.
The sample laws may vary with the visit. -/
def Fits (l : Filter σ) (b : Basis ι ℝ X) (D : Detector A X)
    (u : Reference.Expansion σ A X) (q : σ → I → Letters A)
    (L : (ι →₀ ℕ) → σ → (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ x d, Tendsto (fun s => coeff d
    (taylor ((u D.sites x s).compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap)) -
    L d s (fun i => frequency (q s i) ⟨D.sites,x⟩)) l (𝓝 0)

omit [Fintype A] in
theorem Fits.words (h : Fits l b D u q L) (hr : Reads l q L p) :
    Fixed.Words l b D u (detectorWords D p) := by
  intro x d
  have ht := (h x d).add (hr ⟨D.sites,x⟩ d)
  simp only [sub_add_cancel,zero_add] at ht
  exact (Complex.continuous_ofReal.tendsto _).comp ht

variable [MeasurableSingletonClass A]

theorem two_readings {κ : Type*} {k : Filter κ} {τ : κ → σ}
    {a a' : Reference.Expansion κ A X} (hr : Reads l q L p) (ht : Tendsto τ k l)
    (h₀ : Fits k b D a (q ∘ τ) (fun d => L d ∘ τ))
    (h₁ : Fits k b D a' (fun s i => K.push (q (τ s) i)) (fun d => L d ∘ τ)) :
    Fixed.Words k b D a (detectorWords D p) ∧
    Fixed.Words k b D a' (detectorWords D (Letter.update K _ p)) :=
  ⟨h₀.words (fun x d => (hr x d).comp ht),h₁.words (fun x d => (hr.next K x d).comp ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
