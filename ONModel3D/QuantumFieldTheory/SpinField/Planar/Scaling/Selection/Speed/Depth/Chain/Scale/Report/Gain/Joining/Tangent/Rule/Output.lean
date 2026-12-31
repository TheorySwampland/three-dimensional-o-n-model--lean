module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Update

/-! Padding the omitted center by an independent input does not
change the channel. This permits the same private sampling inequality
as for a full block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Rule

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Normalize (Slot)
open UniqueCFT.Report (Law)
open Draw (Stable variation)

open Chain
open Selection.Letter.Packet.Sensor (step D restrict)
open Recovery.Letter.Restart.Mask (coefficient)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m : ℕ}

def laws (m : ℕ) (P : Reader A) (ω : Field 2) (i : ↥(box m)) :=
  P.law (Meet.Restart.shift i.val ω)

theorem full {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (P : Reader A) (h : ℝ) (ω : Field 2) :
    (Law.array (laws m P (D h m ω))).bind (Meet.Terminal.rule hc 0) =
      ((step h K P).law ω) :=
  restrict (laws m P (D h m ω)) (Meet.Terminal.cell hc)
    (fun _ _ e => Subtype.ext (congrArg (fun i : ↥(box m) => i.val) e)) K.rule

theorem expected (ψ : RealTest) (f : I → RealTest) (g : J → RealTest)
    (m : ℕ) (z : ℝ) (P : Reader (A × Tag.Bits)) (ω : Field 2) :
    Noise.expected (laws m P ω)
        (Noise.column (Noise.scaled m (coefficient m (Tag.menu ψ f) g) z)
          (Tag.mark ∘ Stair.color J Prod.snd)) =
      Block.signal ψ f g m z P ω := by
  funext d
  rw [Noise.expected_column,Draw.expected,Block.signal]
  conv_rhs => rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

theorem output (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (U : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits))
    (P : Reader (A × Tag.Bits)) (h : ℝ) (ω : Field 2) :
    Noise.output (laws m P (D h m ω))
      (Noise.scaled m (coefficient m (Tag.menu ψ f) g) z)
      (Tag.mark ∘ Stair.color J Prod.snd)
      U =
    (step h (Lookup.channel ψ f g m z U) P).law ω := by
  rw [← full (Lookup.interior ψ f g m z U),Lookup.rule]
  let w := coefficient m (Tag.menu ψ f) g
  let j := Stair.color J (Prod.snd : Option I × Fin 2 → Fin 2)
  have he (y : Word (A × Tag.Bits) m) :
      Noise.input (Noise.column (Noise.scaled m w z) (Tag.mark ∘ j)) y =
        Draw.signals m Tag.mark z w j y :=
    funext fun d => Noise.input_column _ _ y d
  change (Law.array _).bind (fun y => U
    (Noise.input (Noise.column (Noise.scaled m w z) (Tag.mark ∘ j)) y)) = _
  simp only [he]
  rfl

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
