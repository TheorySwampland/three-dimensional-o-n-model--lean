module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Actual

/-! Keep the measured finite support inside the square of the layer index, with the extra half-order decay paid by that layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Filter Finset Reference Carrier Growth
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Meet.Taylor (table)
open Shield.Frontier.Letter (Register)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Topology Classical

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m L M : ℕ} {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {η C F : ℝ} {q₀ : Letters B} {hq : Trace.Strict q₀} {X : Type}

def RestrictedActual (X : Type) (l : Filter ι) (E₀ : ι → Experiment B m)
    (hq : Trace.Strict q₀) (L M : ℕ) (η C F : ℝ) : Prop :=
  ∀ i : ℕ, ∀ S : Finset Site, S ⊆ box ((1+i)^2) → S.Nonempty →
    (S.card:ℝ)*(((width m:ℝ)^M)⁻¹)^i ≤ η →
    ∀ g : (↥S → B) → ℝ, (∀ z, |g z| ≤ 1) →
      ∃ z : ι → ℝ, Tendsto z l (𝓝 ((table q₀ hq S).mean g)) ∧
        ∀ᶠ j in l, ∃ n : ℕ, ∃ R : Register X, (∑ k ∈ range n, (R.stops k).card) ≤ S.card ∧
          Layer F L n (schedule (C*((width m:ℝ)^(i/2))⁻¹) ((((width m:ℝ)^M)⁻¹)^i)) 0 R (sample (E₀ j) i S g) (z j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
