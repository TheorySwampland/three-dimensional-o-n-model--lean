module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Degree

/-! All centered nonlinear terms telescope on the actual jet rows. No assumption on the backward law is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field

open Finset Reference
open Meet.Reading (Hilbert Sample positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open Update.Power (Form extract extract_sum weight)
open scoped Classical

open Update.Field (increment)
open Update.Power (center)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (Y : Jet.Field q) (F : Jet.Law A N)

theorem curve (j n : ℕ) (t : ℝ) :
    (Jet.curve (Jet.point hκ hq Y F j) n t).1 =
      Node.flow (fun i => Jet.layers hκ hq Y i j) n t := by
  simp only [Jet.curve,Prod.fst_sum,Prod.smul_fst,Jet.point,Node.flow]

theorem source (n j : ℕ) :
    (Jet.source hc hκ hq Y F n j).1 =
      center (q (j+1)) (increment (nonlinear hc (positive (hq j) hκ)
        (fun i => Jet.layers hκ hq Y i j) n)) := by
  simp only [Jet.source,Jet.term,extract,Prod.fst_sum,Prod.smul_fst,Update.Power.update,
    Update.Field.source,Update.Field.raw,curve,nonlinear,map_sum,map_smul]
  rfl

variable {p : Letters A} (hp : ∀ S x, 0 < entries p S x)

theorem increments (H : ℕ → Layers A) (n : ℕ) :
    increment (nonlinear hc hp H n) =
      ∑ d ∈ range n, ∑ i ∈ range ((n+1)^2+1), Update.Power.weight ((n+1)^2) (n+1) i •
        Update.Field.raw hc hp (d+1) (Node.flow H n i) := by
  simp only [nonlinear,extract,map_sum,map_smul,Update.Field.raw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
