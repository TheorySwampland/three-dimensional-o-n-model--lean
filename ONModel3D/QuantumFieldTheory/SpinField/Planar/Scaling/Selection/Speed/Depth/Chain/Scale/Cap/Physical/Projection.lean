module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic.Period

/-! Read out the actual short period and its local column
against every legal plain exterior, using the same jet. -/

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

open Letter.Period (Neutral)
open Flow.Joint.Change (array realArray localColumn transition)
open Flow.Slot (table)
open Letter.Period.Magnetic.Germ (sample)
open scoped Matrix

open Flow.Mark (Book view Trace observe)
open Eliminate (averaged)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)

variable (n : Neutral s)
    (f : Template σ e u y R q b 1 (averaged σ.system σ.orthogonal e c)
      (averaged σ.system σ.orthogonal e d))
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hd : ∀ z, gram f.frame w.form (D z) = z) (hX : f.book.Printed w.form D f.frame X)
    {r₀ : ℝ} {η : Flow.Wide} (h : Flow.Slot.Room f.frame r₀ η (f.frame.ratio.val^3))
    (p : Flow.Slot.Placement f.frame r₀)

local notation "S₀" => Flow.Invariant.spread σ e u
local notation "P₀" => Flow.Invariant.fold σ e u

set_option maxHeartbeats 3200000 in
include hd hX in
theorem Template.projection (hc : w.seed.Cubic) {l : ℕ} (hl : 0 < l) (he : width m = b^l)
    (M : ℕ) {x : (Fin r → ℝ) → Table.Map f.frame.Tone} (hx : AnalyticAt ℝ x 0)
    (h₀ : x 0 = f.frame.slice (table f.result) η.width)
    (ht : ∀ i, sample a.drift M (fun z => x z i) = reduce a.drift M (Print.scaled f.frame X η.val i)) :
    let Q₀ := Letter.Period.Separated.Quotient a.drift M
    let π₀ := Letter.Period.Separated.project a.drift M
    let A := f.cubic w n M
    IsUnit A ∧
    (1 + array a.drift M ((f.result.solution.equationAt η).period ∘ x))^l * A =
      A * (1 + a.measured M n.increment) ∧
    ∀ O, Book.Remote f.frame O → Flow.Mark.Exterior O → ∀ z : Fin r → Q₀,
      (fun i => sample a.drift M (fun t =>
        observe h (table f.result) x O t (localColumn f.result.solution h p S₀ (x t) (Pi.single i 1))))
        ⬝ᵥ (A *ᵥ z) =
        Short.Cubic.row (J := Q₀) M w π₀ O ⬝ᵥ (Short.Cubic.embedding (J := Q₀) M w π₀ n *ᵥ z) := by
  intro Q₀ π₀ A
  have hf : f.frame.ratio.val^l = (width m:ℝ)^f.frame.long := by
    rw [f.ratio,f.long,he,pow_one,pow_one,Nat.cast_pow]
  have hi := Fields.inverse_jet (F := f.frame) (D := D) M w hd
  have hw := Fields.printed (F := f.frame) (o := table f.result) (D := D) (c := f.book)
    (Y := X) (η := η) (x := x) M w f.result.valid.fit hX hx ht
  have hL := Fields.dilation (J := Q₀) (M := M) (φ := Letter.Period.Separated.project a.drift M)
    w (w.projected M) f.frame.ratio
  have probe := Book.probe (u := r₀) (η := η) (γ := f.frame.ratio.val^3) (J := Q₀) (L := w.jet M) (F := f.frame) (D := Fields.dual a M D)
    (b := f.book) (R := (Trace.jet a.drift M).diagram (table f.result) η x)
    (r := π₀ (w.charge M f.frame.ratio.val⁻¹))
  have hb := probe f.book_ends hi hL h p hw (k := 1) one_pos 0
  have closed := f.closed (J := Q₀) (L := w.jet M) (D := Fields.dual a M D)
  have hr := closed hi (w.jet_cubic M hc)
  have hz := f.simple (L := w.jet M) (B := Fields.dual a M D) (hd := hi)
    h p hx h₀ a.drift M a.experiment.zero hb hl.ne'
  have key := Short.Cubic.chart (D := Fields.dual a M D) (G := f.result.solution) (x := x)
    M w n f.result.data P₀ S₀ h p hx h₀ f.result.valid.paid hi hl hf hc
  have ht₀ := key (c := f.book) (Flow.Invariant.retract σ e u)
    f.result.fold f.result.spread hr.1 hr.2 f.book_ends hw hz
  obtain ⟨hu,⟨T,hT,heq⟩,ho⟩ := ht₀
  refine ⟨hu,?_,fun O hO hV => ?_⟩
  · have ha := Flow.Joint.Arc.Cubic.period f.result.data a.drift M f.long hx h₀ hT
    rw [ha]
    rw [f.long,pow_one] at heq
    exact heq
  have ht₁ := f.book.socket_plain (J := Q₀) (F := f.frame) (w.jet M) (Fields.dual a M D)
    h.fit hO hV.1
  have ht₂ := Short.Cubic.paired_word (J := Q₀) (φ := Letter.Period.Separated.project a.drift M)
    M w O hV
  refine ho O hO (view (w.jet M) O) (Short.Cubic.row (J := Q₀) M w π₀ O) ?_ ?_
  · exact ht₁
  exact ht₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
