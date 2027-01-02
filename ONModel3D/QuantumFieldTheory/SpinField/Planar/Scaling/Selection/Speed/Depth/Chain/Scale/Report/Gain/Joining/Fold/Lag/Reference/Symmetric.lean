module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Spatial

/-! Every retained coefficient of the observed direction is invariant under an internal color permutation, even after restricting to the lower visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Critical Filter Finset Reference PowerSeries WordJet
open Meet (PositiveScale)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier (canon)
open Meet.Weight (actual)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

theorem observed {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {β : Group3 →* Equiv.Perm A} {q : Letters A}
    (hp : ∀ S x, 0 < entries q S x) (Z : Hilbert q) (h : Update.Invariant β (canon hp Z))
    {a : Group3} (ha : a.1 = 1) (n : ℕ) (y : Word A n) :
    Potential.Center.observe hp n Z (β a ∘ y) = Potential.Center.observe hp n Z y := by
  rw [Potential.Center.observe_eq,← Actual.Parity.local_action β ha]
  exact h.partial n a y

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem fixed_coefficient (i : I) (n : ℕ) :
    ∀ᶠ t in g, ∀ x : X, ∀ a : Group3, a.1 = 1 → ∀ b : ℕ, ∀ y : Word A b,
      let hp := positive (p.lower t (p.R t)) hκ
      let H := d.field t x n (p.R t) (B i)
      Potential.Center.observe hp b H (v.U.letter a ∘ y) = Potential.Center.observe hp b H y := by
  have hi : Potential.Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous
      D p.W.sites p.geometry.floor (B i) p.Y p.F (d.V i) (d.T i) := d.solved i
  filter_upwards [Potential.Center.symmetric hi n] with t ht x a ha b y
  dsimp only
  rw [d.field_basis]
  exact observed _ _ (ht x (p.R t) (by omega)) ha b y

theorem fixed_basis (hw : PositiveScale g w) (hJ : Depth.Common g w J) (k : ℕ) :
    ∀ᶠ z : ℕ × ℕ in TreeJet.late g (actual w J), ∀ i : I, ∀ x : X,
      Fixed (n := z.2^2) v.U.letter k
        (fun y => Lag.fieldSeries d z.1 z.2 y i x) := by
  have ht := (eventually_all_finset (univ : Finset I)).mpr fun i _ =>
    (eventually_all_finset (range (k+1))).mpr fun n _ => fixed_coefficient d i n
  filter_upwards [(Panel.lower_time hw hJ).eventually ht] with z hz i x a ha y n hn
  simp only [Lag.fieldSeries,coeff_mk]
  exact hz i (mem_univ _) n (mem_range_succ_iff.mpr hn) x a ha _ y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
