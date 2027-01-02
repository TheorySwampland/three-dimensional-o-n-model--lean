module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Ambient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Re-express a centered product on any other cylinder carrying the same ambient insertion and the same label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Critical Finset WordJet PowerSeries Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open Layout (point mark mesh height)
open Compare (fine coarse fineRead coarseRead fineSite coarseSite)
open TreeJet (Kernel Model report)
open Exchange.Lift (view)
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i D k l : ℕ} {p : Site} {R ρ τ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {E : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {lab : Fin 2 → A → ℝ}


open Actual.Ancestor.Insert (pair)
open TreeJet (Baseline Consistent table)
open Exchange.Lift (same)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Recovery.Layer.Band.Tree (combine)

variable [Nonempty A] {S T : Finset Site} {q : ℤ}
    {V : (↥S → A) → Direction}

theorem transfer (h : Baseline E s q) (hc : Consistent E s q) (x : X)
    (V : (↥S → A) → Direction) (V' : (↥T → A) → Direction)
    (G : (↥S → A) → Direction) (f : (↥T → A) → ℝ) (D : Direction)
    (hv : ∀ y, V (view S y) = V' (view T y))
    (hg : ∀ y, G (view S y) = C (f (view T y))*D) :
    (table h S x).law (G*center (table h S x) V) =
      D * pair (table h T x).law f V' := by
  let F := (fun z => (C (f z)*center (table h T x) V' z)*D)
  have he : (table h S x).law (G*center (table h S x) V) = (table h T x).law F := by
    have h₁ : (table h S x).law 1 = (table h T x).law 1 := same h hc x fun _ => rfl
    refine same h hc x fun y => ?_
    simp only [Pi.mul_apply,hg,F,center,hv,h₁,same h hc x hv]
    ring
  rw [he,mul_comm D,← center_read,← TreeJet.Model.law_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
