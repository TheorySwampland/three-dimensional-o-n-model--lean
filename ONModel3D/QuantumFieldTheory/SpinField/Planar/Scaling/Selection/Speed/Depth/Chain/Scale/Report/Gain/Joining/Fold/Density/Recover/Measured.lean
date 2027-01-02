module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Recorded

/-! Use the same sampled coefficient rows for the derivative test and for every covariance, including the vacuum factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Filter Finset Reference Actual
open Critical
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)

open Real (exp)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j e : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Potential.Directions p B)

theorem measured (p : Potential.Profile v g w Z D hκ r f S χ) (k : ℕ) :
    ∀ᶠ t in g, Z t = p.q t (p.R t) ∧
      Lag.Panel.Displays (measured_rows (Jet.row p.R p.F) t) (Jet.row p.R p.F t) (k+1) ∧
      ∀ x, ‖x‖ ≤ 1 → ∀ a < k, p.F t x a (p.R t) 1 = 0 := by
  have hp := p.series.priced (z := fun s (_ : ℤ) => p.q s (p.R s)) (.of_forall fun _ => rfl)
  filter_upwards [Lag.Panel.shows p (k+1),p.geometry.positions,
    (eventually_all_finset (range k)).mpr (fun a _ => hp.unit a)] with t hs ht hu
  exact ⟨congrArg Z ht.symm,hs,fun x hx a ha => hu a (mem_range.mpr ha) x hx⟩

open Potential.Cell (value)
open Potential.Center (corrected)

omit [FiniteDimensional ℝ X] in
theorem basis (t j : ℕ) (i : I) (x : X) :
    (fun a => Lag.Panel.field d t j a i x) =
      value hκ p.lower (corrected hκ p.lower p.F (d.V i)) t x (p.R t) (j^2) := by
  rw [← d.columnAt_basis i]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end
