module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Jet

/-! The physical calibration fixes the ordinary Gram inverse. Its
lift and the corresponding cut program give the formal magnetic
readings at all widths from a single list of measured moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field
open Annulus.Symmetry (sector fixedEigen)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram Book)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Low.Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (w : Fields a α)
    {R : Spacing} {q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {b j : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}

local notation "T" => MvPowerSeries (Fin r) ℝ

set_option maxHeartbeats 700000 in
theorem Template.printed (t : Template σ e u y R q b j c d) :
    ∃ (D : Module.End T (κ → T)) (X : Flow.Family → T),
      (∀ z, gram t.frame w.form (D z) = z) ∧ t.book.Printed w.form D t.frame X ∧
      (∀ η : Flow.Wide, ∀ i, constantCoeff (Print.scaled t.frame X η.val i) =
        t.frame.slice (Flow.Slot.table t.result) η.width i) ∧
      ∀ (M : ℕ) (η : Flow.Wide) (x : (Fin r → ℝ) → Table.Map t.frame.Tone),
        AnalyticAt ℝ x 0 →
        (∀ i, Letter.Period.Magnetic.Germ.sample a.drift M (fun z => x z i) =
          Speed.Depth.Radial.Magnetic.Word.Profile.reduce a.drift M (Print.scaled t.frame X η.val i)) →
        t.book.Printed (w.jet M) (Fields.dual a M D) t.frame
          ((Flow.Mark.Trace.jet a.drift M).diagram (Flow.Slot.table t.result) η x) := by
  obtain ⟨D,hd,hE⟩ := w.formal_inverse t.result.valid t.result.control.dual'
  have hx := Print.canonical_printed t.book t.frame w.form D
  exact ⟨D,_,hd,hx,w.slice t.result.valid t.book_ends hE t.result.solution.steady hx,
    fun M _ _ ha hh => w.printed M t.result.valid.fit hx ha hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
