module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Ceiling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Limit
import Mathlib.Tactic.Linarith

/-! Choose the width only after fixing the dilation. This simultaneously pays for the physical cost of one warning and for the coarser levels shared by all warnings. -/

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

structure Scheme (g : Menu ν m N η χ c₀) (H t θ : ℝ) where
  large : 100 ≤ t
  wide : 100 ≤ H
  sensor : 100*((g.R:ℝ)+2) ≤ H
  minimum : (g.minimum:ℝ) ≤ H
  C : ℝ
  positive : 0 < C
  allowance : Ceiling m g.R C
  charge : ∀ v : ℕ, H ≤ v → C*(24*log t) ≤ g.speed * v
  price : ∀ v : ℕ, H ≤ v → costAt g.speed g.multiplier v ≤ θ
  rare : 0 < θ
  rate : θ ≤ t^(-(24:ℝ))

variable {g : Menu ν m N η χ c₀}

theorem scheme (g : Menu ν m N η χ c₀) (ht : 100 ≤ t) (hθ : 0 < θ)
    (hθ' : θ ≤ t^(-(24:ℝ))) : ∃ H, Nonempty (Scheme g H t θ) := by
  obtain ⟨C,hC,h⟩ := ceiling g.positive g.R
  obtain ⟨H,hH⟩ := low_cost g.speed_pos g.multiplier_pos hθ
  let H₀ := max (100:ℝ) (100*((g.R:ℝ)+2))
  let H₁ := max (g.minimum:ℝ) H
  let H₂ := C*(24*log t)/g.speed
  let H₃ := max (max H₀ H₁) H₂
  have a : H₀ ≤ H₃ := (le_max_left _ H₁).trans (le_max_left _ _)
  have b : H₁ ≤ H₃ := (le_max_right H₀ _).trans (le_max_left _ _)
  refine ⟨H₃,⟨ht,(le_max_left _ _).trans a,(le_max_right _ _).trans a,
    (le_max_left _ _).trans b,C,hC,h,?_,?_,hθ,hθ'⟩⟩
  · exact fun v hv => (div_le_iff₀' g.speed_pos).mp ((le_max_right _ _).trans hv)
  exact fun v hv => hH v (((le_max_right _ _).trans b).trans hv)

namespace Scheme

variable (h : Scheme g H t θ)

include h

theorem span_bound : 60*span g.R (ranks N g.R) g.m₀ ≤ H := by
  linarith only [g.ample_test (le_refl g.minimum),g.step.big,h.minimum]

theorem sensor_bound : (100:ℝ)*g.R ≤ H := by linarith only [h.sensor]

theorem depth [Fintype I] (c : Chart m n H t p d) (i : Position d) :
    H ≤ ((4*c.u i:ℕ):ℝ) := by
  push_cast
  linarith only [h.wide,c.large i]

theorem raw_minimum [Fintype I] (c : Chart m n H t p d) (i : Position d) :
    g.minimum ≤ 4*c.u i := Nat.cast_le.mp (h.minimum.trans (h.depth c i))

end Scheme

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
