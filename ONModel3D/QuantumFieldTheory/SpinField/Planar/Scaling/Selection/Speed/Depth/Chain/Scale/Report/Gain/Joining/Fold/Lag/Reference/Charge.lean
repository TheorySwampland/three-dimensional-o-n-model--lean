module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Symmetric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price

/-! Use the zero-error estimate for the coordinate pullback so that changing both colors also preserves the actual scalar insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Critical Filter Reference PowerSeries WordJet
open Meet (PositiveScale)
open Meet.Resolvent (Sequence)
open Meet.Weight (actual)
open Recovery.Letter (Word)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ))))

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem fixed_charge (hw : PositiveScale g w) (hJ : Depth.Common g w J) (k : ℕ) :
    ∀ᶠ z : ℕ × ℕ in TreeJet.late g (actual w J), ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      Fixed v.U.letter k (charge d R z.1 z.2 x y) := by
  filter_upwards [fixed_basis d hw hJ k] with z hz x hx y hy a ha t n hn
  have ht := Panel.pull_difference B.toBasis (Window.direction R (fun _ => -(z.2:ℤ)) z.1)
    (n := n) (f := fieldSeries d z.1 z.2 (v.U.letter a ∘ t))
    (g := fieldSeries d z.1 z.2 t) (le_refl (0:ℝ))
    (fun i j hj u _ => by rw [hz i u a ha t j (hj.trans hn),sub_self,abs_zero]) hx hy
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
