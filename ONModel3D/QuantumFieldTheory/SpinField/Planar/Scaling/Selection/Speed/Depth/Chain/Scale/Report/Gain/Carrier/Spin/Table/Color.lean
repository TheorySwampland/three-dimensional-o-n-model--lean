module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Advance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Color.Output

/-! A balanced terminal lookup carries a colored signed variation
to a colored variation of the parent, also after wall projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Layer.Band.Tree (child combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open UniqueCFT.Report (Law)
open Chain.Gain (Tangent)
open Chain.Gain.Private (Colored differential_bits differential_carries)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I J : Type} [Fintype A] {l : ℕ}
    {P : Sensor (A × Tag.Bits) 0 l} {V : Ω → A × Tag.Bits → ℝ}
    {D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)}

private theorem colored (h : Colored V) (hP : Tag.Aligned l P.read)
    (ψ : RealTest) (f : I → RealTest) (u : J → RealTest) (m : ℕ) (z : ℝ) (hd : Lookup.Balanced D) :
    Colored (Gain.Private.output m (Lookup.update ψ f u m z D) P V) := by
  intro g U hU σ b
  let K := Lookup.update ψ f u m z D
  let T := Lookup.transmit ψ f u m z D
  have hK (y : Word (A × Tag.Bits) m) : Tag.marginal (K 0 y) = T (fun i => (y i).2) := by
    unfold K T Lookup.update Lookup.transmit Draw.step Tag.panel
    refine congrArg (fun x => Tag.marginal (D x)) ?_
    funext a
    cases a <;> rfl
  change (∑ a, Gain.Private.output m K P V (rotateConfig U σ) (a,g.bits b)) =
    ∑ a, Gain.Private.output m K P V σ (a,b)
  simp only [Gain.Private.output]
  rw [differential_bits _ _ _ T hK,differential_bits _ _ _ T hK]
  refine differential_carries g (fun i => hP.rotated g U hU σ (child m 0 i)) ?_ T
    (Lookup.transmit_move ψ f u m z hd g) b
  intro i c
  exact h g U hU (StatisticalMechanics.shift (Stress.Fixed.Construction.Mesh.Root.Block.center 0 l i.val) σ) c

theorem advance (hv : Tangent l V) (hl : 1 ≤ l) (ha : Tag.Aligned l P.read)
    (hp : ∀ i a, Continuous fun σ => (P.read σ i).mass a)
    (ψ : RealTest) (f : I → RealTest) (u : J → RealTest) (m : ℕ) (z : ℝ) (hd : Lookup.Balanced D) :
    Tangent (combine m l) (Gain.advance m (Lookup.update ψ f u m z D) P V) := by
  let K := Lookup.update ψ f u m z D
  have hc := Gain.Private.output_continuous K hp hv.continuous
  have hs := Gain.Private.output_support K P hv.support
  have hz := Gain.Private.output_zero K P hv.zero
  have hL : 1 ≤ combine m l := by unfold combine; omega
  exact ⟨Gain.Private.wall_continuous hc,Gain.Private.wall_support hL hc hs,Gain.Private.wall_zero hc hz,
    (colored hv.color ha ψ f u m z hd).wall hc _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table
