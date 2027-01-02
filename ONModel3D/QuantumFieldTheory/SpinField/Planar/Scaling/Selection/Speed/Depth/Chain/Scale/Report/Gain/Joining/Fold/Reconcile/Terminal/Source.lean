module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Terminal.Single

/-! The independent single-letter readings recover exactly the original normalized product. No averaging or replacement occurs in this identification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Terminal

open Critical Reference Network Finset TreeJet WordJet
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Survey (Index)
open Relay.Layout (Readout level domain)
open Absolute (actual list placed Realizes)
open Lag.Puncture (original source)
open scoped Classical

variable {κ A X : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {R ρ r : Spacing}
    {t : F.Tone} {u : Words t} {m N j B n k s l P D : ℕ}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {σ δ ε H A₂ C : ℝ}
    {h : Relay.Layout.Context K N j B n 0 R ρ F b ε r}
    {f : ℕ → Readout A Direction m N j ρ} {Q : Model (↥(domain m j) → A)}
    {a : Index (list b t l u) → Location.Index b n}

omit [Fintype A] in
private theorem same {S : Finset Site} (y : ↥S → A) (V : Signal.Mark → A → Direction)
    {p q : Signal.Mark} (he : p = q) (hp : p.1 ∈ S) (hq : q.1 ∈ S) :
    V p (y ⟨p.1,hp⟩) = V q (y ⟨q.1,hq⟩) := by subst q; rfl

theorem letter (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r)
    (ha : Realizes b r t l u a) (lab : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) :
    (∏ i, report (point h (a i)) (original lab U s j x (actual F r (a i)))) =
      source lab U s j x (list b t l u) (ha.domain h) := by
  funext y
  rw [Finset.prod_apply,source]
  refine prod_congr rfl fun i _ => ?_
  rw [point,Expense.point_report]
  exact same y (original lab U s j x) (ha.site i).symm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Terminal
end
