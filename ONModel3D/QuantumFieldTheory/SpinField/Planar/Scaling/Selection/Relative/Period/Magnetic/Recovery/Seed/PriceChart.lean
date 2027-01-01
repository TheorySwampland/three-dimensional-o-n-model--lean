module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Interface

/-! The graded chart and the field print express both analytic paths on the same input variables. -/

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


open Network.Flow.Joint.Change (localColumn realArray)
open Flow.Slot (pairing)

variable {δ : ℝ} (w : Neutral s)
    (h : Room t.frame δ θ (t.frame.ratio.val^3))

def ChartRows (x : (Fin r → ℝ) → Table.Map t.frame.Tone) : Prop :=
  ∃ B : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M),
    ∀ O : Family, Mark.Exterior O → Mark.Book.Remote t.frame O →
      ∀ z : Fin r → Q₀,
      (fun j => sample a.drift M (fun ξ =>
        pairing h.fit.one h.upper θ O t.result.table (x ξ)
          (localColumn t.result.solution h (t.placement δ h.lower)
            S₀ (x ξ) (Pi.single j 1)))) ⬝ᵥ (B *ᵥ z) =
        Short.Cubic.row (J := Q₀) M W π₀ O ⬝ᵥ
          (Short.Cubic.embedding (J := Q₀) M W π₀ w *ᵥ z)

variable (hx : FiniteChart t J a.drift Y M μ x) (hw : μ.val ≤ θ.val)
local notation "ξ" => t.frame.widen μ.val θ.val ∘ x
local notation "ζ" => X.F.widen μ.val θ.val ∘ (J.move ∘ x)

include hx hw in
theorem matches_chart (z : Fin r → ℝ) :
    Matches t.gain.a θ t.result.table X.o ((t.gain.down ∘ ξ) z) (ζ z) := by
  rw [hx.moved θ hw]
  exact J.readAt t.result.solution.steady θ ((ξ) z)

variable {he : Outer v} {z : Level s he 3} (pr : Projection z) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (u₀ : Fin r → Jet ℂ n)

include hx hw heq in
theorem realize_rows (h' : Room X.F u θ (X.F.ratio.val^3))
    (hc : ChartRows (M := M) t W w h (t.gain.down ∘ ξ)) :
    ∃ V : Values n (Mass X.F u),
      Recognizes pr w W u₀ ψ (exteriorRead hn φ h'.fit.one h'.upper θ X.o ζ) V := by
  have hs := hx.strong θ hw
  have h₁ : AnalyticAt ℝ (t.gain.down ∘ ξ) 0 := (t.gain.down.analyticAt _).comp hs.analytic
  have h₂ : (t.gain.down ∘ ξ) 0 = t.frame.slice t.result.table θ.width := by
    rw [Function.comp_apply,hs.base,t.gain.down_slice]
  have h₃ : AnalyticAt ℝ ζ 0 := by
    rw [hx.moved θ hw]
    exact (J.move.analyticAt _).comp hs.analytic
  have hr : Local.Link.Same t.frame X.F :=
    ⟨J.period.symm,J.long.symm,J.protect.symm,J.ends.symm⟩
  have h₄ : Room X.F u θ (t.frame.ratio.val^3) := by rw [hr.ratio]; exact h'
  obtain ⟨B,hB⟩ := hc
  exact ⟨_,calibrated_column pr w W hn heq u₀ t.result.data h h₄
    (t.placement δ h.lower) X.c t.gain.one S₀ h₁ h₂ h₃ J.period J.long J.protect J.ends
    (matches_chart t J hx hw) B hB⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
