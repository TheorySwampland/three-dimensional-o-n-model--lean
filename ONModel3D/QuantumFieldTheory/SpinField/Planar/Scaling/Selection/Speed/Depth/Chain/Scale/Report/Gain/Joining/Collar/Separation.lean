module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Wide

/-! The polynomial volume cost was absorbed before taking the
stationary limit. The remaining exponential tends to zero at the
common outer radius independently of the exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Letter.Packet.Field.Annulus (within beyond band)
open Division (center Covers)

variable {i : Site} {n k : ℕ} {R : ℝ}

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

open Division (Separates)
open Real (exp)
open Critical.Cut (box_subset)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {L : ℕ} {d C : ℝ}

theorem separation (hR : 0 < R) (hq : Trace.Strict q)
    (hd : 0 < d) (h : Passage.Collar q L d C) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, Separates q (inner R n) (outer R n) (annulus R n) ε := by
  have he := edge_limit hR
  have ht : Tendsto (fun n => C*exp (-(d*edge R n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using! (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp he).const_mul_atTop hd)).const_mul C
  intro ε hε
  filter_upwards [contains hR,he.eventually (eventually_ge_atTop 4),
    he.eventually (eventually_ge_atTop L),ht.eventually_le_const hε] with n hs hn hl hh
  exact separates hq hs fun N hN =>
    (h (by unfold edge; omega : 9*(8*unit R n) ≤ 8*edge R n) hn hl hN).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
