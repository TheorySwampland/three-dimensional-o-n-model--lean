module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Test

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Block
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The bounded trigonometric products, with their actual analytic
graph values, span every regular projected word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)


structure Packet (t : Kit X.F u Δ η) (n : ℕ) where
  color : Fin n → Fin 2
  box : Tray X n
  frequency : Fin n → Positive

namespace Packet

variable {X t} (c : Packet X t n)

def mass (d : ℝ) :=
  group X c.box (fun i => t.mode (c.color i) (c.frequency i).val d)

theorem analytic : AnalyticAt ℝ c.mass Δ := by
  have h : AnalyticAt ℝ (fun d i => t.mode (c.color i) (c.frequency i).val d) Δ :=
    AnalyticAt.pi fun i => t.analytic _ _
  exact (analyticAt_const (v := ∏ i, (X.F.ends.unit.val / (c.box.scale i).val)^Δ)).smul
    ((c.box.product η X.h.fit.one X.h.upper).analyticAt.comp h)

end Packet

def generated : Submodule ℝ L :=
  Submodule.span ℝ (Set.range fun z : Σ n, Packet X t n => X.m.Q (z.2.mass Δ))

theorem group_tested (B : Tray X n) (l : L →L[ℝ] ℝ) (Y : Fin n → W) (i : Fin n) :
    Tested (fun z => l (X.m.Q (group X B (Function.update Y i z)))) := by
  obtain ⟨v,hv⟩ := Spherical.Projection.Coordinate.tested X l
  unfold group
  simp only [map_smul,smul_eq_mul,hv]
  exact (product_tested B η X.h.fit.one X.h.upper Y i v).mul _

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
