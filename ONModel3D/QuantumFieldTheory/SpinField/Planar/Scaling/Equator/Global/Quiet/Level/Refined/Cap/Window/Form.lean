module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Join the limiting half edge to the three fixed exterior
terms. The resulting form is local on either enlarged side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Cap.Local (Ladder rail empty_sum)
open Refined.Form (exterior)
open Corner.Mix (reading_smul)
open Belt (Paid)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x y Ω : H}
    {P Q R A : VonNeumannAlgebra H} {κ b i o : ℝ} {c : ℂ} {step : ℕ → ℝ}

def form (P Q R : VonNeumannAlgebra H) (M : Set ℂ → VonNeumannAlgebra H) (Ω : H)
    (κ : ℝ) (step : ℕ → ℝ) (c : ℂ) (b i o : ℝ) (x : H) :=
  head P Q R M x Ω + mass M Ω κ step (ball c b) (ring c i o) x

def innerForm (M : Set ℂ → VonNeumannAlgebra H) (Ω : H)
    (κ : ℝ) (step : ℕ → ℝ) (c : ℂ) (b i o : ℝ) :=
  form (M (ball c i)) (M (ball c b)) (M (ball c o)) M Ω κ step c b i o

def outerForm (M : Set ℂ → VonNeumannAlgebra H) (Ω : H)
    (κ : ℝ) (step : ℕ → ℝ) (c : ℂ) (b i o : ℝ) :=
  form (M (ball c o)).commutant (M (ball c b)).commutant (M (ball c i)).commutant M Ω κ step c b i o

theorem localize (h : Blend.Prepared A Ω x) (hR : R ≤ A) : Blend.Prepared R Ω x := by
  obtain ⟨Y,hY,rfl⟩ := h
  exact ⟨Y,anti hR hY,rfl⟩

theorem form_affine [TopologicalSpace.SeparableSpace H] (w : Vacuum Ω)
    (l : Ladder P Q R Ω) (h : Paid Ω P Q R) (hR : R ≤ A)
    (hi : M ∅ ≤ P) (ho : Apart (M ∅) Q) (he : Approximable (M ∅))
    (hf : Blend.Affine A Ω (mass M Ω κ step (ball c b) (ring c i o))) :
    Blend.Affine A Ω (form P Q R M Ω κ step c b i o) := by
  constructor
  · intro x _ a ha
    simp only [form,head,rail,exterior,Read.Mix.value_smul _ _ ha,reading_smul _ _ _ ha,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,mass_scale ha]
    ring
  intro x y u v hx hy hu hv e
  have hr {z} (hz : Blend.Prepared A Ω z) := l.ready w h (localize hz hR)
  have h₁ := l.sum w (e.mono hR) (hr hx) (hr hy) (hr hu) (hr hv)
  have h₂ := empty_sum l w.unit hi ho he (e.mono hR) (hr hx) (hr hy) (hr hu) (hr hv)
  unfold form head
  linarith only [h₁,h₂,hf.pair hx hy hu hv e]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
end
