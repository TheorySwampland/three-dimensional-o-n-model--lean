module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Square

/-! A bounded rare factor gains a square root of its mean in the first moment and preserves the previous quadratic bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Letter.Packet.Field.Annulus (Local Prediction within band)
open Recovery.Strong.Magnetic (info_mono)
open scoped RealInnerProductSpace

variable {P : FieldLaw 2} {r R : Spacing} {X Y U V Z F : Φ → ℝ}
    {a b η T : ℝ} {j : ℕ}

theorem insert (h : Local r X) (hf : Local r F)
    (hu : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) : Local r (X * F) := by
  obtain ⟨C,hC⟩ := h.bounded
  refine ⟨h.inside.mul hf.inside,C,fun ω => ?_⟩
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hu ω).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hu ω).2).trans (hC ω)

theorem insert_norm (h : Local r X) (hf : Local r F)
    (hu : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) :
    lpNorm (X * F) 2 P.toMeasure ≤ lpNorm X 2 P.toMeasure := by
  refine le_of_sq_le_sq ?_ lpNorm_nonneg
  rw [← square ((insert h hf hu).mem P 2),← square (h.mem P 2)]
  refine integral_mono ((insert h hf hu).mem P 2).integrable_sq
    (h.mem P 2).integrable_sq fun ω => ?_
  rw [Pi.mul_apply,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hu ω).1 (hu ω).2)

theorem insert_mean (h : Local r X) (hf : Local r F)
    (hu : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) (he : (∫ ω, F ω ∂P.toMeasure) ≤ η) :
    (∫ ω, |(X * F) ω| ∂P.toMeasure) ≤ lpNorm X 2 P.toMeasure * Real.sqrt η := by
  simp only [Pi.mul_apply,abs_mul,abs_of_nonneg (hu _).1]
  have hx := h.mem P 2
  have h₁ := paired hx.abs (hf.mem P 2)
  rw [lpNorm_abs hx.aestronglyMeasurable] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (norm_rare (hf.mem P 2) hu he) lpNorm_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
