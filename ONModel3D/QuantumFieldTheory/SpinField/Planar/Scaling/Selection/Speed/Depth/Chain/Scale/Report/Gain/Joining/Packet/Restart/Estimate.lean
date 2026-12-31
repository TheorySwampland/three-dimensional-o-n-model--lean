module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Word
import Mathlib.Tactic.Positivity

/-! Use the same depth for bounded columns at the base law and across a real neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}


open Recovery.Letter (Word)
open Letter.Packet.Sensor (Approaches step)
variable {I : Type*} {l : Filter I} {ν : I → FieldLaw 2} {d : I → ℝ}
    {V : I → Reader A} {C ε : ℝ}

theorem column (hμ : ConformalLaw μ Δ) (hC : 0 ≤ C) (hε : 0 < ε)
    (h : cost μ P Q ≤ ε^2 / (2*C*C*(box n).card + 1)) (f : Word A n → ℝ)
    (hf : ∀ x, |f x| ≤ C) :
    lpNorm (mean P n f - mean Q n f) 2 μ.toMeasure ≤ ε := by
  rw [Low.norm_square ((mean_measurable P n f).sub
    (mean_measurable Q n f)).aestronglyMeasurable]
  refine Real.sqrt_le_iff.mpr ⟨hε.le,(column_square hμ P Q hC hf).trans ?_⟩
  have hc : 0 ≤ cost μ P Q := integral_nonneg (variation_nonneg _)
  have ht := (le_div_iff₀ (by positivity)).mp h
  rw [mul_comm] at ht
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc).trans ht

theorem estimate (h : Approx l ν d K U V)
    (hc : ∀ᶠ i in l, ConformalLaw (ν i) (d i))
    (n : ℕ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in l, ∀ f : Word A n → ℝ, (∀ x, |f x| ≤ C) →
      lpNorm (mean (V i) n f - mean (chain (d i) K U j) n f) 2 (ν i).toMeasure ≤ ε := by
  filter_upwards [h (ε^2 / (2*C*C*(box n).card + 1)) (by positivity)] with j hj
  filter_upwards [hj,hc] with i hi hi'
  exact column hi' hC hε hi

theorem base (hw : Approaches μ (fun n => (step Δ K)^[n] U) W)
    (hμ : ConformalLaw μ Δ) (n : ℕ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ f : Word A n → ℝ, (∀ x, |f x| ≤ C) →
      lpNorm (mean W n f - mean (chain Δ K U j) n f) 2 μ.toMeasure ≤ ε := by
  filter_upwards [center hw (show 0 < ε^2 / (2*C*C*(box n).card + 1) by positivity)] with j hj
  exact column hμ hC hε hj

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
