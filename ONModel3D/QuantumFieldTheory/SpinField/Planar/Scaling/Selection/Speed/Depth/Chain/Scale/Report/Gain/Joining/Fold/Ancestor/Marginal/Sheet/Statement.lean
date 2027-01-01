module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Sheet.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Residual


/-! Package the correction and both marginal bounds on the very same finite experiment used for the ancestor transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Sheet

open Finset PowerSeries WordJet UniqueCFT.Report Reference
open WordJet.Refine (project)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open Meet.Reading (positive)
open Update (Layers)
open Update.Ring (Step)
open Correction (cost base reciprocal Reveals)
open scoped Classical

variable {A I : Type} {k m N r s : ℕ} {δ D E : ℝ}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q z : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

def law (N : ℕ) :=
  attach (table q hq (box (combine N m))) (kernel (Meet.Terminal.support hc N))

def Ready (H G : ℕ → Layers A) (d : Word A N → I) (k r : ℕ) (E B : ℝ) :=
  let p := law hc hq N
  let W := Marginal.weight H (combine N m) ∘ Prod.fst (β := Word A N)
  let U := Marginal.weight G N
  ∃ L : Word A N → Direction,
    (∀ x y, d x = d y → L x = L y) ∧ (∀ x, constantCoeff (L x) = 1) ∧
    Residual p Prod.snd (d ∘ Prod.snd) W (U ∘ Prod.snd) (L ∘ Prod.snd) k r E B B B ∧
    BoundedJet (table z hz (box N)) k (2*(2*r)) B U ∧
    BoundedJet p k (2*(2*r)) B W ∧
    BoundedJet p k (2*r) B (fun x => (project univ p.mass (d ∘ Prod.snd) W x)⁻¹)

variable {E' B B' : ℝ} {d : Word A N → I} {H G : ℕ → Layers A}

theorem Ready.mono (h : Ready hc hq hz H G d k r E B) (he : E ≤ E') (hb : B ≤ B') :
    Ready hc hq hz H G d k r E' B' := by
  obtain ⟨L,hl,h₀,hR,hu,hw,hi⟩ := h
  exact ⟨L,hl,h₀,⟨hR.defect.mono he,hR.weight.mono hb,hR.inverse.mono hb,
    hR.distant.mono hb,hR.output.mono hb⟩,hu.mono hb,hw.mono hb,hi.mono hb⟩

theorem prediction (H : ℕ → Layers A) (x : Word A (combine N m) × Word A N) :
    project univ (law hc hq N).mass Prod.snd
      (Marginal.weight H (combine N m) ∘ Prod.fst) x = Node.prediction hc hq H N x.2 := by
  rw [show (law hc hq N).mass = jointWeight (table q hq (box (combine N m)))
    (kernel (Meet.Terminal.support hc N)) from rfl,given_output]
  simp only [Node.prediction,Grade.mean,smul_eq_C_mul,Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Sheet
end
