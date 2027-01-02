module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Scheme
import Mathlib.Tactic.Linarith

/-! Increase the width of the original menu until it pays for a prescribed test exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (MeshScale)
open Shield.Cascade.Placement (rate)
open Experiment (Layout)
open Real (log)

variable {k i₀ R : ℕ} {L : Layout m} {C : ℝ}

open MeasureTheory StatisticalMechanics
open Shield.Lattice (Menu decay coefficient ranks span)
open Shield.Raw.Gate (low_cost)
open Chain.Scale.Report.Gain.Joining.Projection (costAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {N : ℕ} {η χ c₀ θ : ℝ}

variable {g : Menu ν m N η χ c₀} {P₁ : ℝ}

def Scheme.Allows (h : Scheme g H t θ) (P₁ : ℝ) : Prop :=
  (∀ v : ℕ, H ≤ v → h.C*(P₁*log t) ≤ g.speed * v) ∧ θ ≤ t^(-P₁)

theorem scheme_for (g : Menu ν m N η χ c₀) (ht : 100 ≤ t) (hθ : 0 < θ)
    (hP : 24 ≤ P₁) (hθ' : θ ≤ t^(-P₁)) :
    ∃ H, ∃ h : Scheme g H t θ, h.Allows P₁ := by
  have ht' : 1 ≤ t := by linarith only [ht]
  have hθ₀ := hθ'.trans (Real.rpow_le_rpow_of_exponent_le ht' (neg_le_neg hP))
  obtain ⟨H,⟨h⟩⟩ := scheme g ht hθ hθ₀
  let H₁ := max H (h.C*(P₁*log t)/g.speed)
  have hg : H ≤ H₁ := le_max_left _ _
  let w : Scheme g H₁ t θ :=
    ⟨h.large,h.wide.trans hg,h.sensor.trans hg,h.minimum.trans hg,h.C,h.positive,h.allowance,
    fun v hv => h.charge v (hg.trans hv),fun v hv => h.price v (hg.trans hv),h.rare,h.rate⟩
  refine ⟨H₁,w,?_,hθ'⟩
  exact fun v hv => (div_le_iff₀' g.speed_pos).mp ((le_max_right _ _).trans hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
