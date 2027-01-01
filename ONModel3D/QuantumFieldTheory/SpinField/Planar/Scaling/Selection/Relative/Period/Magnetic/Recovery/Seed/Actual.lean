module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Project

/-! Produce the common insertion at the chosen stationary width on the actual higher priced frame. -/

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


variable (w : Neutral s) (hf : FieldPrint t W D Y)
    (hx : FiniteChart t J a.drift Y M μ x) (hw : μ.val ≤ θ.val)
    (h : Room X.F u θ (X.F.ratio.val^3))
    {he : Outer v} {z : Level s he 3} (pr : Projection z) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (u₀ : Fin r → Jet ℂ n)

include hx hw hf heq in
theorem actual_column (hc : W.seed.Cubic) {g : ℕ} (hg : 0 < g)
    (hh : X.F.ratio.val^g = (width m:ℝ)^X.F.long) :
    ∃ V : Values n (Mass X.F u),
      Recognizes pr w W u₀ ψ (exteriorRead hn φ h.fit.one h.upper θ X.o
        (X.F.widen μ.val θ.val ∘ (J.move ∘ x))) V := by
  have hr : Local.Link.Same t.frame X.F :=
    ⟨J.period.symm,J.long.symm,J.protect.symm,J.ends.symm⟩
  rw [← hr.ratio,J.long] at hh
  let h₀ := t.room h.lower h.upper h.width
  exact realize_rows t J W w h₀ hx hw pr hn heq u₀ h
    (project_rows t J W w hf hx hw h₀ hc hg hh)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
