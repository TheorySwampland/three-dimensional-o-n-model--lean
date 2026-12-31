module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Place
import Mathlib.Tactic.Ring

/-! The exponent dependence of a fixed placement outside a
positive radius is one scalar factor per magnetic test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (mass Atom)
open Stress.Insertion.Radial (state)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

open Reference
open Letter.Packet.Field (mean mean_measurable abs_mean_le)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Sensor (Approaches step)
open scoped BoundedContinuousFunction

variable {A : Type} [Fintype A] {m n : ℕ} {L : Channel (width m) A}
    {U W : Reader A} {V : I → Reader A} {P : I → FieldLaw 2}
    {G : I → Reference.Source}

open Stress.Multiple.Expansion.Window (placeTest)
open Letter.Packet.Field.Annulus (Local)

theorem change_test (Δ d : ℝ) (r : Spacing) (f : RealTest) :
    placeTest d r 0 f = r.val^(d-Δ) • placeTest Δ r 0 f := by
  rw [placeTest,placeTest,_root_.smul_apply,_root_.smul_apply,smul_smul,
    ← Real.rpow_add r.property,show d-Δ + (Δ-3) = d-3 by ring]

theorem placed_component (Δ d : ℝ) (r : Spacing) (b : Block) (i : Fin b.n) :
    (b.place d r 0).tests i = r.val^(d-Δ) • (b.place Δ r 0).tests i := by
  change componentTest (N := 2) (b.l i) (placeTest d r 0 (b.f i)) =
    _ • componentTest (N := 2) (b.l i) (placeTest Δ r 0 (b.f i))
  rw [change_test Δ d]
  unfold componentTest
  rw [map_smul]

theorem placed_value (Δ d : ℝ) (r : Spacing) (b : Block) (ω : Field 2) :
    (b.place d r 0).value ω = (r.val^(d-Δ))^b.n * (b.place Δ r 0).value ω := by
  change (∏ i : Fin b.n, ω ((b.place d r 0).tests i)) =
    _ * ∏ i : Fin b.n, ω ((b.place Δ r 0).tests i)
  simp only [placed_component Δ d,map_smul,smul_eq_mul,Finset.prod_mul_distrib,
    Fin.prod_const]

theorem Tests.placed (h : Tests l P V Q W) (hd : Tendsto δ l (𝓝 Δ))
    {g : I → Recovery.Letter.Word A n → ℝ} {f : Recovery.Letter.Word A n → ℝ}
    (hf : Tendsto g l (𝓝 f)) (b : Block) (r : Spacing) :
    Tendsto (fun i => ∫ ω, mean (V i) n (g i) ω * (b.place (δ i) r 0).value ω ∂(P i).toMeasure)
      l (𝓝 (∫ ω, mean W n f ω * (b.place Δ r 0).value ω ∂Q.toMeasure)) := by
  have ht : Tendsto (fun i => (r.val^(δ i-Δ))^b.n) l (𝓝 1) := by
    simpa only [sub_self,Real.rpow_zero,one_pow] using
      (tendsto_const_nhds.rpow (hd.sub_const Δ) (.inl r.property.ne')).pow b.n
  have hu := ht.mul (h hf (b.place Δ r 0))
  rw [one_mul] at hu
  refine hu.congr fun i => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [placed_value Δ (δ i),mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
