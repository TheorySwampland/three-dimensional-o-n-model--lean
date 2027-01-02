module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Intermediate.Row

/-! The moment order and the polynomial degree of the derivative error can be fixed before choosing its exponential precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Intermediate

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slot)
open Fold.Potential.Perturb (differential functional state)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j e : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Fold.Potential.Profile v g w Z D hκ r f S χ)
    [l.NeBot] [FiniteDimensional ℝ X] {ξ : X} {V : Fields X p.q} {T : Laws A X S}
    (b : p.Holds ξ V T)
    (hξ : ‖ξ‖ ≤ 1) (he : Tendsto e l g)

include b hξ he in
theorem result (hW : Scope.Window l (Scope.scale j) (p.R ∘ e) (S ∘ e)) (n : ℕ) :
    ∃ k a : ℕ, 2 ≤ k ∧ ∀ M : ℕ, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      Reverse.Cost (p.q (e s) (p.R (e s))) k a (exp (-(M:ℝ)*j s))
        (differential p.F ξ (e s) x n (p.R (e s)) - T (e s) x n (p.R (e s))) := by
  obtain ⟨y,hy,hr,hf⟩ := space hW
  obtain ⟨k,hk,hu⟩ := row p b hξ he hy hr n
  refine ⟨k,k,hk,fun M => ?_⟩
  filter_upwards [hu,hf M,hy.pos] with s hs hp hl x hx
  exact (hs x hx).mono hl.le le_rfl le_rfl hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Intermediate
end
