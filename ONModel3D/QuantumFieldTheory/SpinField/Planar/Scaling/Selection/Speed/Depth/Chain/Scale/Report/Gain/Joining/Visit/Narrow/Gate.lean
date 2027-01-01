module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Transport

/-! Index a wall by the graph under inspection and a valid cut of one
of its chains. Every sample under a wall integral belongs to the
original family of ready word requests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Meet Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Network.Diagram (Chain)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ} {b : Book κ}
    {ε : ℝ} {a : ℕ → ℝ} {B D : ℕ} {l : Filter ℕ}

structure GateRequest (F : Flow.Frame κ) (b : Book κ) (ε : ℝ) (a : ℕ → ℝ) (B D : ℕ) where
  label : Label F.size a B
  chain : Chain (form label.tone)
  level : ℕ
  row : κ
  col : κ
  active : level < (form label.tone).2.2 chain + 1
  checks : (wall b label.tone chain level).Checks (Ready ε label.tone (depth a D label.time))

abbrev GatesAt (F : Flow.Frame κ) (a : ℕ → ℝ) (B : ℕ) :=
  ∀ q : Label F.size a B, Gates q.tone → ℝ

namespace GateRequest

variable (U : Supply F a B) (V : GatesAt F a B)

def time (v : GateRequest F b ε a B D) := v.label.time

abbrev block (v : GateRequest F b ε a B D) := wall b v.label.tone v.chain v.level

def average (i j : κ) (v : GateRequest F b ε a B D) :=
  ((v.block.outside i).mul (v.block.inside j)).average (U v.label)

def request (i j : κ) (s : Graph.Sample (average (b := b) (ε := ε) (D := D) U i j)) :
    Request F ε a B D :=
  ⟨s.1.label,_,s.1.checks i j s.2⟩

omit [Fintype κ] in
theorem sampled (i j : κ) (P : ℝ → Graph.Slot → Prop)
    (h : ∀ᶠ x : Request F ε a B D in comap Request.time l, P (a x.time) (x.value U)) :
    ∀ᶠ s : Graph.Sample (average (b := b) (ε := ε) (D := D) U i j)
      in comap Sigma.fst (comap time l), P (a s.1.time) (Graph.sample (average U i j) s) := by
  filter_upwards [tendsto_comap.eventually (tendsto_comap.eventually (eventually_comap.mp h))]
    with s hs
  exact hs (request U i j s) rfl

variable [DecidableEq κ]

def system (v : GateRequest F b ε a B D) : Graph.Template κ :=
  v.block.template (U v.label) (Matrix.of fun x y => V v.label (v.chain,v.level,x,y))

def value (M : ℝ) (v : GateRequest F b ε a B D) :=
  (system U V v).slot M v.row v.col

end GateRequest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
