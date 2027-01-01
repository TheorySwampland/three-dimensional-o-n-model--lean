module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.PriceChart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Joint

/-! The calibrated invariant column on the physical template gives all ordinary cubic rows on the original frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed


open Critical Network Network.Flow
open Speed.Depth.Chain.Scale.Report.Gain.Joining
open Precision.Seed.Bare.Rooted
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Letter.Packet.Field.Low (Setup Outer)
open Magnetic.Short.Free (Fields)
open Selection.Return.Local (Level Projection)
open Magnetic.Germ (specialize sample)
open MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Flow.Slot (Room Mass)
open scoped Classical Topology Matrix

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α) {M n : ℕ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}

local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "S₀" => Grade.Fixed.spread sp e q
local notation "P₀" => Grade.Fixed.fold sp e q


open Flow.Mark (Book panel gram)
open Flow.Mark.Group (action coeff)

theorem calibrated_closed {E : Type} [CommRing E] [Algebra ℝ E]
    {L' : Mark.Space E →ₗ[E] E} {D' : Module.End E (κ → E)}
    (hd : ∀ x, gram t.frame L' (D' x) = x)
    (hL : ∀ g x, L' (action E g x) = L' x) :
    let b := panel t.frame L' D' hd
    let P' := coeff E (Grade.Fixed.fold sp e q)
    let S' := coeff E (Grade.Fixed.spread sp e q)
    Pole.Enclosed b S' P' ∧ ∀ x g, action E g (b.F (S' *ᵥ x)) = b.F (S' *ᵥ x) :=
  ⟨fun z k => t.row hd hL k z,t.column hd⟩

variable (w : Neutral s) (hf : FieldPrint t W D Y)
    (hx : FiniteChart t J a.drift Y M μ x) (hw : μ.val ≤ θ.val)
    (h : Room t.frame u θ (t.frame.ratio.val^3))

local notation "ξ" => t.frame.widen μ.val θ.val ∘ x

include hx hw hf in
theorem project_rows (hc : W.seed.Cubic) {g : ℕ} (hg : 0 < g)
    (hh : t.frame.ratio.val^g = (width m:ℝ)^t.frame.long) :
    ChartRows (M := M) t W w h (t.gain.down ∘ (t.frame.widen μ.val θ.val ∘ x)) := by
  have hs := hx.strong θ hw
  have h₁ : AnalyticAt ℝ (t.gain.down ∘ ξ) 0 := (t.gain.down.analyticAt _).comp hs.analytic
  have h₂ : (t.gain.down ∘ ξ) 0 = t.frame.slice t.result.table θ.width := by
    rw [Function.comp_apply,hs.base,t.gain.down_slice]
  let c := t.placement u h.lower
  have hi := Fields.inverse_jet (F := t.frame) (D := D) M W hf.dual
  have hW := Fields.printed (F := t.frame) (o := t.result.table) (D := D) (c := t.book)
    (Y := Y) (η := θ) (x := t.gain.down ∘ ξ) M W t.result.valid.fit hf.words h₁ hs.ordinary
  have hL := Fields.dilation (J := Q₀) (M := M) (φ := Letter.Period.Separated.project a.drift M)
    W (W.projected M) t.frame.ratio
  have probe := Book.probe (η := θ) (γ := t.frame.ratio.val^3) (u := u) (J := Q₀) (L := W.jet M) (F := t.frame) (D := Fields.dual a M D)
    (b := t.book) (R := (Mark.Trace.jet a.drift M).diagram t.result.table θ (t.gain.down ∘ ξ))
    (r := (π₀) (W.charge M t.frame.ratio.val⁻¹))
  have hba := probe t.book_ends hi
  have hbb := hba hL
  have hb := hbb h c hW (k := 1) one_pos 0
  have hc₁ := calibrated_closed (E := Q₀) (L' := W.jet M) (D' := Fields.dual a M D) t
  have hc₂ := hc₁ hi (W.jet_cubic M hc)
  have hz := t.simple (L := W.jet M) (B := Fields.dual a M D) (hd := hi)
    h c h₁ h₂ a.drift M a.experiment.zero hb hg.ne'
  have key := Short.Cubic.chart (D := Fields.dual a M D) (G := t.result.solution)
    (x := t.gain.down ∘ ξ) M W w t.result.data P₀ S₀ h c h₁ h₂ t.result.valid.paid hi hg hh hc
  have ho := (key (c := t.book) (Grade.Fixed.retract sp e q) t.result.fold t.result.spread
    hc₂.1 hc₂.2 t.book_ends hW hz).2.2
  let B := Short.Cubic.basis (J := Q₀) M W π₀ (Joint.Change.realArray a.drift M (P₀))
    (Joint.Change.realArray a.drift M t.result.data.project) w t.frame
  refine ⟨B,fun O hV hO => ?_⟩
  have hh₁ := t.book.socket_plain (J := Q₀) (F := t.frame)
    (W.jet M) (Fields.dual a M D) h.fit hO hV.1
  have hh₂ := Short.Cubic.paired_word (J := Q₀) M W π₀ O hV
  have hh₃ := ho O hO (Mark.view (W.jet M) O) (Short.Cubic.row (J := Q₀) M W π₀ O) hh₁ hh₂
  exact hh₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
