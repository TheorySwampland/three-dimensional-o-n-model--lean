module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Symmetry

/-! The centered insertion is invariant under the joint spatial and
color action on its entire box, to every retained order. The order of
the charge and the order of the marginal are kept separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Filter Finset Reference WordJet PowerSeries
open Meet (PositiveScale)
open Meet.Weight (actual)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Expense (Same)
open scoped Classical

def Fixed {A : Type} (β : Group3 →* Equiv.Perm A) (k : ℕ) {n : ℕ} (V : Word A n → Direction) : Prop :=
  ∀ a : Group3, ∀ y : Word A n, Same k (V (carryWord β a n y)) (V y)

open Actual Potential Lag
open Meet.Resolvent (Sequence)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)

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

theorem field_fixed (i : I) (n : ℕ) :
    ∀ᶠ t in g, ∀ x : X, ∀ a : Group3, ∀ b : ℕ, ∀ y : Word A b,
      let hp := Meet.Reading.positive (p.lower t (p.R t)) hκ
      let H := d.field t x n (p.R t) (B i)
      Potential.Center.observe hp b H (carryWord v.U.letter a b y) =
        Potential.Center.observe hp b H y := by
  have hi : Potential.Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous
      D p.W.sites p.geometry.floor (B i) p.Y p.F (d.V i) (d.T i) := d.solved i
  filter_upwards [Potential.Center.symmetric hi n] with t ht x a b y
  dsimp only
  rw [d.field_basis,Potential.Center.observe_eq]
  exact (ht x (p.R t) (by omega)).partial b a y

theorem basis_fixed (hw : PositiveScale g w) (hJ : Depth.Common g w J) (k : ℕ) :
    ∀ᶠ z : ℕ × ℕ in TreeJet.late g (actual w J), ∀ i : I, ∀ x : X,
      Fixed (n := z.2^2) v.U.letter k (fun y => fieldSeries d z.1 z.2 y i x) := by
  have ht := (eventually_all_finset (univ : Finset I)).mpr fun i _ =>
    (eventually_all_finset (range (k+1))).mpr fun n _ => field_fixed d i n
  filter_upwards [(Lag.Panel.lower_time hw hJ).eventually ht] with z hz i x a y n hn
  simp only [fieldSeries,coeff_mk]
  exact hz i (mem_univ _) n (mem_range_succ_iff.mpr hn) x a _ y

variable [FiniteDimensional ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ))))

theorem charge_fixed (hw : PositiveScale g w) (hJ : Depth.Common g w J) (k : ℕ) :
    ∀ᶠ z : ℕ × ℕ in TreeJet.late g (actual w J), ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      Fixed (n := z.2^2) v.U.letter k (charge d R z.1 z.2 x y) := by
  filter_upwards [basis_fixed d hw hJ k] with z hz x hx y hy a t n hn
  have ht := Lag.Panel.pull_difference B.toBasis (Window.direction R (fun _ => -(z.2:ℤ)) z.1)
    (n := n) (f := fieldSeries d z.1 z.2 (carryWord v.U.letter a (z.2^2) t))
    (g := fieldSeries d z.1 z.2 t) (le_refl (0:ℝ))
    (fun i j hj u _ => by rw [hz i u a t j (hj.trans hn),sub_self,abs_zero]) hx hy
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
