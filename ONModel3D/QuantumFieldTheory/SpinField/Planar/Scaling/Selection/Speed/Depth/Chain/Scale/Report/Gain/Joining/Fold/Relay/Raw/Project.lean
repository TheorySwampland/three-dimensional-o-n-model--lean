module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Read the marked product on a common parent box with the exact original labels and separate its scalar normalization. -/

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


open Meet.Reading (project)
open Exchange.Lift (onto)

variable {S : Finset Site} {u : List Signal.Mark}

def test (j : ℕ) (u : List Signal.Mark) (lab : Fin 2 → A → ℝ) (h : Lag.sites j u ⊆ S) :=
  Lag.product j u lab ∘ project h

omit [Fintype A] in
theorem test_view (h : Lag.sites j u ⊆ S) (lab : Fin 2 → A → ℝ) (y : Site → A) :
    test j u lab h (view S y) = Lag.product j u lab ((Lag.sites j u).restrict y) := rfl

theorem present (w : Word) (h : Lag.sites j (code τ r w) ⊆ S) (i : Fin w.length) :
    point 0 r (w.outer i) ∈ S := by
  have hi : i.val < (code τ r w).length := by simp [code]
  have hh := h (Lag.pinned j (code τ r w) ⟨i.val,hi⟩)
  rw [entry] at hh
  exact hh

omit [Fintype A] in
theorem test_product [Nonempty A] (w : Word) (h : Lag.sites j (code τ r w) ⊆ S)
    (lab : Fin 2 → A → ℝ) (y : ↥S → A) :
    test j (code τ r w) lab h y =
      ∏ i : Fin w.length, lab (w.label i) (y ⟨point 0 r (w.outer i),present w h i⟩) := by
  obtain ⟨a,rfl⟩ := onto S y
  exact product τ r w j lab a

omit [Fintype A] in
theorem scale (h : Lag.sites j u ⊆ S) (lab : Fin 2 → A → ℝ) (ζ : ℝ) (y : ↥S → A) :
    test j u (fun a v => ζ*lab a v) h y = ζ^u.length * test j u lab h y :=
  Lag.Panel.scaled_product ζ lab u j (project h y)

omit [Fintype A] in
theorem bounded (h : Lag.sites j u ⊆ S) {lab : Fin 2 → A → ℝ}
    (hl : ∀ a v, |lab a v| ≤ 1) (y : ↥S → A) :
    |test j u lab h y| ≤ 1 :=
  Lag.Panel.product_bound lab hl (project h y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
