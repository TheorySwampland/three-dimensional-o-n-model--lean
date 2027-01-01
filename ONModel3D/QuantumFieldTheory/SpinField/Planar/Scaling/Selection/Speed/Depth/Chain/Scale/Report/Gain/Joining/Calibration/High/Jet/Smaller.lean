module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Actual

/-! The smaller cube has the same moved coordinates. -/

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

variable {u' : ℝ} (hf : FieldPrint t W D Y)
    (hc : FieldChart t J W D Y M μ x) (hw : μ.val ≤ θ.val)
    (h : Room X.F u' θ (X.F.ratio.val^3)) (c : Slot.Placement X.F u')
local notation "J₀" => J.localize t.result.solution.steady h c
local notation "ζ" => X.F.widen μ.val θ.val ∘ (J.move ∘ x)

include hf hc

theorem smaller_chart : FieldChart t J₀ W D Y M μ x := by
  have hn := finite_chart t J₀ hc.1.weak
  exact ⟨hn,fun _ he => FieldPrint.trace t J₀ W hf hn he⟩

include hw c

theorem local_bound (hd : 3 < d)
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) :
    ∃ (R : ℕ → Values n (Mass X.F u') →L[ℝ] Values n (Mass X.F u'))
      (l : List ℝ) (C b : ℝ), 0 ≤ C ∧
      SpectrumBound h (exteriorRead hn ψ h.fit.one h.upper θ X.o ζ) R l C b :=
  FieldPrint.cutoff t J₀ W hf hd (smaller_chart t J W hf hc h c).1 hw h.width hn ψ

theorem local_column (w : Neutral s) {he : Outer v} {z : Level s he 3}
    (pr : Projection z) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (u₀ : Fin r → Jet ℂ n) (hcub : W.seed.Cubic)
    {j : ℕ} (hj : 0 < j) (hr : X.F.ratio.val^j = (width m:ℝ)) :
    ∃ V : Values n (Mass X.F u'),
      Recognizes pr w W u₀ ψ (exteriorRead hn φ h.fit.one h.upper θ X.o ζ) V := by
  have hl : 0 < X.F.long := Nat.pos_of_ne_zero X.F.long_pos
  refine actual_column t J₀ W w hf (smaller_chart t J W hf hc h c).1 hw h pr hn heq u₀
    hcub (Nat.mul_pos hj hl) ?_
  change X.F.ratio.val^(j*X.F.long) = (width m:ℝ)^X.F.long
  rw [pow_mul,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
