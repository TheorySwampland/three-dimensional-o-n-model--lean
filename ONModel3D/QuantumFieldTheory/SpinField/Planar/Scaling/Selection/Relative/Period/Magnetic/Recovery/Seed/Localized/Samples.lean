module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith

/-! Obtain the calibrated grid samples at any lattice power of the physical scale on the same compensated chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology


open Network Network.Flow
open Module
open Network.Flow.Mark (Book Space Trace view)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short (Cloud locations)
open Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (realForm)
open Recovery.Local.Link (Sheet)
open Full (testAt normal_test)
open QFTInfra.Foundation (Point)

open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (entry)
open Speed.Depth.Radial.Magnetic.Word.Seed (physical mark shifted above remainder)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances)
open MeasureTheory


open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (Supply)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply (Gap)
open Network.Eliminate (low)
open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic.Germ (specialize)
open Selection.Return.Local.Response (lower Moves)
open Slot (scale)
open Cylinder (extent)
open Mark.Book (Remote)

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {σ d q L₀ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ L₀)]
    (X : Supply κ Q Δ L₀ d q η) (hd : 3 ≤ d)
    (W : Fields a (Δ+2*σ)) (hg : Gap σ Q Δ d) (hσ : Δ+2*σ ≤ 3) (sp : Flow.Spectrum Q Δ)
    {p n M : ℕ} {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {y : (Fin r → ℝ) → Table.Map X.F.Tone} (S : Sheet hn ψ X.h X.o y)
    {ρ : Group3 →* Equiv.Perm A} (hs : v.U.letter = bits ρ)
    {U : Values n (A × Tag.Bits → Mass X.F q)}
    (hU : ∀ i, Initial.Orbit.project v.U.letter (U i) = U i)
    {b : Mark.Book κ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    (hy : y 0 = X.base) (hends : X.F.ends = b.ends)
    (hinv : Mark.Orbit.Invariant b (Letter.Period.Separated.Quotient a.drift M))
    (hgram : ∀ z, Mark.gram X.F (W.jet M) (Fields.dual a M D z) = z)
    (hpr : b.Printed (W.jet M) (Fields.dual a M D) X.F
      (fun w => (X.m.a⁻¹)^count w.2 • (Mark.Trace.jet a.drift M).diagram X.o η y w))
    (hp : 0 < p) (hB : X.F.ratio.val^p = (width m:ℝ))

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
variable (he : S.form = W.read M ((realForm n).val.comp ψ))
    (ht : 0 < Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.entry v.system v.W 0 0) (hw : W.seed = physical v hs ht)
    {law : Letter.Pattern (A × Tag.Bits) → Jet ℂ n}
    (hl : ∀ t, ((realForm n).val.comp ψ)
      (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = law t)
    (hr : Reads hn ψ X.h (o := X.o) (y := y) U law)
    {h₀ : Outer v} {z : Level s h₀ 3} (π : Projection z) (w : Neutral s)
    {τ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize ψ f = Jet.project n (specialize τ f))
    {u : Fin r → Jet ℂ n} (hu : Moves a (M+1) w τ u)
    {V : Values n (Mass X.F q)} (hv : Recognizes π w W u τ S.probes V)
    (hlaw : Axis.Mixed.Laws π w W.spectrum W.seed W.ratio (lower a (M+1) τ))
    {N e : ℕ} {G : Fin r → (↥(box N) → A × Tag.Bits) → MvPowerSeries (Fin r) ℝ}
    (hG : Seeded a (M+1) w W.spectrum N G)
    (hf : (scale X.F (p*e)).val * (extent (box N) + q) ≤ q)
    {R : ℕ → Values n (Mass X.F q) →L[ℝ] Values n (Mass X.F q)}
    {l : List ℝ} {C β : ℝ} (hb : SpectrumBound X.h S.probes R l C β)

include hd hg hσ sp hs hU hy hends hinv hgram hpr hp hB he ht hw hl hr heq hu hv hlaw hG hb in

theorem physical_samples {u₀ : ℝ} (houter : u₀ < 1/2) (t : ℕ) (a₀ : Spacing)
    (ha : a₀.val = ((width m:ℝ)^t)⁻¹) :
    Samples U (box N) (combine a (M+1) τ u G) X.h p t a₀ (width m:ℝ)
      (exteriorRead hn ψ X.h.fit.one houter η X.o y) V := by
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) X.h.lower
  obtain ⟨j,hf,he'⟩ := (eventually_fits X.F p hB (Smooth.base_one v) hq (box N)).exists
  have hgrid : ∃ i : ℤ, a₀.val = X.F.period^i := by
    refine ⟨-((X.F.long*(p*t) : ℕ) : ℤ),?_⟩
    rw [ha,← Slot.scale_lattice,Slot.scale_val,pow_mul,hB]
  have h := realize X hd W hg hσ sp S hs hU hy hends hinv hgram hpr hp hB he ht hw hl hr π w heq
    hu hv hlaw hG hf hb hq.le
  intro k E
  exact samples U (box N) (combine a (M+1) τ u G) hn ψ X.o S.analytic S.invariant houter ha hgrid
    (Smooth.base_one v) hB hb hf he' h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
