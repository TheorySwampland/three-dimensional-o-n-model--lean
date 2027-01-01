module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Posterior
import Mathlib.Tactic.Linarith

/-! Recover an arbitrary exterior multiplier from its measurable coordinates and remove the approximation tolerance before restoring its magnitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open MeasureTheory Filter
open Product (Capped)
open Stress.Fixed.Gap.Report (Test)
open scoped Classical

variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X W : Ω → ℝ} {δ B : ℝ} {y : Ω → Y}

variable {E : Type} [mE : MeasurableSpace E] {z : Ω → E}

theorem factor (hy : keys y ≤ mΩ) (hz : Measurable z) (hX : Limited μ X)
    (h : ∀ G : E → ℝ, Test G 1 → ∀ ε > (0:ℝ), Controlled μ y X (G ∘ z) (δ+ε))
    (hB : 0 ≤ B) (hW : Measurable[mE.comap z] W) (hw : ∀ᵐ ω ∂μ, |W ω| ≤ B) :
    |(∫ ω, μ[X | keys y] ω * W ω ∂μ) - ∫ ω, X ω * W ω ∂μ| ≤ (2*δ)*B := by
  obtain ⟨G,hG,he⟩ := Ring.remote_test hB hW hw
  have hg : Limited μ (G ∘ z) := ⟨hG.1.comp hz,.of_forall fun _ => hG.2 _⟩
  have h₁ (f : Ω → ℝ) :
      (∫ ω, f ω * W ω ∂μ) = (∫ ω, f ω * (G ∘ z) ω ∂μ) * B := by
    rw [← integral_mul_const]
    refine integral_congr_ae (he.mono fun ω hω => ?_)
    simp only [hω,Function.comp_apply,mul_assoc]
  rw [h₁,h₁,← sub_mul,abs_mul,abs_of_nonneg hB]
  refine mul_le_mul_of_nonneg_right (le_of_forall_pos_le_add ?_) hB
  intro ε hε
  exact (posterior hy hX hg (h G hG _ (half_pos hε))).trans (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
