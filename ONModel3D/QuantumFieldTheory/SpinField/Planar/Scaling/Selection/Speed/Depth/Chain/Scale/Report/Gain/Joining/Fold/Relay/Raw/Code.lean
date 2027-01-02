module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Ambient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Decode the actual exterior list on each mesh, including an empty word and repeated color labels. -/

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


def atom (τ r : Spacing) (w : Word) (i : Fin w.length) : Signal.Mark :=
  (point 0 r (w.outer i),height τ r,w.label i)

def code (τ r : Spacing) (w : Word) : List Signal.Mark :=
  List.ofFn (atom τ r w)

def index (τ r : Spacing) (w : Word) : Survey.Index (code τ r w) ≃ Fin w.length :=
  finCongr List.length_ofFn

theorem entry (τ r : Spacing) (w : Word) (i : Survey.Index (code τ r w)) :
    (code τ r w).get i = atom τ r w (index τ r w i) :=
  List.get_ofFn (atom τ r w) i

theorem word_product (τ r : Spacing) (w : Word) {M : Type} [CommMonoid M]
    (G : Signal.Mark → M) :
    (∏ i : Survey.Index (code τ r w), G ((code τ r w).get i)) =
      ∏ i, G (atom τ r w i) :=
  Fintype.prod_equiv (index τ r w) _ _ fun i => congrArg G (entry τ r w i)

omit [Fintype A] in
theorem product (τ r : Spacing) (w : Word) (j : ℕ) (lab : Fin 2 → A → ℝ) (y : Site → A) :
    Lag.product j (code τ r w) lab ((Lag.sites j (code τ r w)).restrict y) =
      ∏ i, lab (w.label i) (y (point 0 r (w.outer i))) :=
  word_product τ r w (fun a => lab a.2.2 (y a.1))

theorem normalize (τ r : Spacing) (w : Word) (lab : Fin 2 → A → ℝ)
    (E : ℤ → Expansion ℕ A X) (s j : ℕ) (x : X) :
    Lag.normalize lab E s j (code τ r w) x =
      ∏ _ : Fin w.length, Relay.Positive.divisor lab E s (-(j:ℤ)) x (height τ r) :=
  word_product τ r w (fun a => Relay.Positive.divisor lab E s (-(j:ℤ)) x a.2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
