module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Panel

/-! # Changing the physical magnetic unit

One common multiplication of all weights keeps the reading vector
fixed, including at zero weights. It scales the uniform cap by a
single bound for the ratio of magnetic masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology
local notation "Ω" => SpinConfiguration 2


open Planar.Recovery.Layer (rescale rescale_fits)
def Measured (ν : ℕ → ProbabilityMeasure Ω) (a : ℕ → Spacing) (A B : ℕ → Finset Site) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i : ℕ in atTop,
    ∃ Y : Ramp.Panel, (Y.support : Set Site) ⊆
        Planar.Recovery.location (a i) ⁻¹' {x : Point 2 | 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 9} ∧
      (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) ∧
      Reads (ν i) (Planar.Recovery.Panel.mass (ν i) (a i)) Y (A i) (B i) d ∧
      Reads (ν i) (Planar.Recovery.Panel.mass (ν i) (a i)) Y (B i) (A i) d

variable {ν : ℕ → ProbabilityMeasure Ω} {a : ℕ → Spacing} {A B : ℕ → Finset Site}

theorem rescale_vector {Z : ℝ} (hZ : 0 < Z) (X : ℝ) (Y : Ramp.Panel) :
    vector Z (rescale X Z Y) = vector X Y := by
  funext σ i
  change Real.sqrt (Y.weight i.1.val / X * Z / Z) * (σ i.1.val).val i.2 =
      Real.sqrt (Y.weight i.1.val / X) * (σ i.1.val).val i.2
  rw [mul_div_cancel_right₀ _ hZ.ne']

theorem Noisy.measured (h : Noisy ν a A B)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, 0 < mass (ν i) (a i) ∧
      0 < Planar.Recovery.Panel.mass (ν i) (a i) ∧
      Planar.Recovery.Panel.mass (ν i) (a i) ≤ C * mass (ν i) (a i)) :
    Measured ν a A B := by
  intro d hd
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨M,hM,hm⟩ := h d hd
  refine ⟨M*C,mul_pos hM hC,?_⟩
  filter_upwards [hm,hb] with i hi hu
  obtain ⟨Y,hy,hw,h₁,h₂⟩ := hi
  have hf : Y.Fits Y.support M := ⟨Finset.Subset.refl _,hw⟩
  obtain ⟨hp,hq,hc⟩ := hu
  refine ⟨rescale _ _ Y,hy,(rescale_fits hf hp hq hc).2,?_⟩
  unfold Reads
  simp only [rescale_vector hq]
  exact ⟨h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel
end
