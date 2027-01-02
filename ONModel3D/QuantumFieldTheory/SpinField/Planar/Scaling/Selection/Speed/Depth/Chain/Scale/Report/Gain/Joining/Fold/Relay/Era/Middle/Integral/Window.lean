module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Cost

/-! Choose one precision for all cell and boundary comparisons before fixing the low clock or the observation multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Filter MeasureTheory Finset WordJet PowerSeries Reference
open QFTInfra.Foundation (Point)
open Network.Flow.Mark (Book)
open Lag.Puncture
open Survey (Index)
open Real (exp)
open scoped Classical Topology


open Meet (window depth PositiveScale)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {m g k B : ℕ} {D₀ L₀ σ α : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
local notation "Y₁" => fun j => Survey.shell m g (Survey.thickness 4 j)


theorem Budgeted.windowEstimate (hw : PositiveScale l w) (hτ : b.unit.val ≤ 1)
    (hσ : 0 ≤ σ) (hD : 0 ≤ D₀) (hL : 1 ≤ L₀)
    (hc : Budgeted l w U K g mark F b α k B D₀ L₀)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction) (M : ℕ) :
    ∃ N : ℕ, ∀ G L : ℝ, ∀ᶠ D in atTop, ∀ᶠ s in l,
      let j := depth w D s
      let W := window w s
      ∀ t : F.Tone, F.size t ≤ B*W → ∀ u : Contact.Words t, Ready α t j u →
      let p := Contact.marks b t j u
      let T := Survey.panel K ((Y₁) j) mark p
      Expense.Record K g j p ∧
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ∀ f : Point 2 → Direction,
      ∀ h : Fin u.toList.length → Point 2 → Direction, ∀ n ≥ N,
      Collection K ((Y₁) j) mark U s j (V s j) x y b u (exp (-σ*W)) (exp (σ*W))
        G L W (w s) k n f h →
      let a := C (1/2:ℝ) * T.series (Profile.test U s (-(j:ℤ))) x
      testNorm k 1 (Belt.retained K ((Y₁) j) mark U s j (V s j) x y p
        (exp (-σ*W)) (F.period^j*exp (σ*W)) -
        aggregate b u (exp (-σ*W)) (exp (σ*W)) a f h) ≤ w s^M := by
  obtain ⟨m₁,h₁⟩ := charge hw hD hL k M
  obtain ⟨N,hN⟩ := Tile.compare F hw hτ hσ m₁
  refine ⟨N,fun G L => ?_⟩
  filter_upwards [hc,hN (widthPrice F G L)] with D hd ht
  filter_upwards [hd,ht,h₁,hw.pos,hw.zero.eventually_le_const zero_lt_one,hw.large]
    with s hs hv he hp hw₁ hW j W t hsize u hu p T
  obtain ⟨hr,hn,ha⟩ := hs t hsize u hu
  obtain ⟨hm,hh⟩ := hv t u α hu
  refine ⟨hr,?_⟩
  intro x hx y f h n hn₁ hread a
  exact ((hread.relax ⟨hp.le,hw₁⟩ hn₁).approximate ⟨hp.le,hw₁⟩ hW hm hh (ha x hx)).trans (he p.length hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
