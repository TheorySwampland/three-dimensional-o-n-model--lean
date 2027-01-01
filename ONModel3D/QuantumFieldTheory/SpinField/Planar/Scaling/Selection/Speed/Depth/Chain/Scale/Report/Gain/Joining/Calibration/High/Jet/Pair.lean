module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Power

/-! Compare the two physical evaluations using the narrow common source and the same high arc. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

namespace Bare.Rooted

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
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Packet.Field.Low (Setup)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Letter.Packet.Field.Model Q Δ m (A × Planar.Recovery.Letter.Tag.Bits)} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α)


open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Recovery (exteriorRead)

variable {M n j k : ℕ} {σ : ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}

open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic.Recovery (Values Agreement observed)

variable {Θ : Type} [Fintype Θ]
    (W₀ : Fields a (Δ+2*σ)) (hf : FieldPrint t W₀ D Y)
    (hd : 3 < d) (hg : Supply.Gap σ Q Δ d) (hσ : Δ+2*σ ≤ 3)
    (hj : 0 < j) (hB : X.F.ratio.val^j = (width m:ℝ)) (hk : 0 < k)
    {ρ : Group3 →* Equiv.Perm A} (hρ : v.U.letter = bits ρ)
    (S : Letter.Period.Magnetic.Report.Step X.F u Δ σ m (A × Tag.Bits) Θ)
    (hw : μ.val ≤ S.η.val) (hθ : S.η.val ≤ 1/10)
    (ho : S.op = (X.atWidth S.η hθ).replacement hg sp k)
    (hm : S.mark = Tag.mark) (hclear : 1 < S.clearance)
    (hrow : S.weights.Realizes v.K S.mark S.r)

local notation "ζ" => X.F.widen μ.val S.η.val ∘ (J.move ∘ x)

open Letter.Period.Magnetic.Recovery.Full.Step (localJet)
open Selection.Return.Local (Level Projection)
open Selection.Return.Local.Response (Moves)
open Letter.Packet.Field.Low (Outer)
open UniqueCFT.Rigidity.Arc (Jet realForm)
open Letter.Period.Magnetic.Germ (specialize formal)
open Letter.Period.Magnetic.Recovery.Seed (Samples combine Seeded Recognizes)

variable {U : Table.Map X.F.Tone → A × Tag.Bits → Slot.Mass X.F u}
    {V₀ : A × Tag.Bits → Slot.Mass X.F u}
    (hU : S.Branch (Initial.Orbit.project (bits ρ)) V₀ U)
    {u₀ b : ℝ} (H : Letter.Period.Magnetic.Report.Region S.grading u u₀ S.r b)
    (h : Slot.Room X.F u₀ S.η (X.F.ratio.val^3)) (c : Slot.Placement X.F u₀)
    (hb : 1 < b)
    (ht : 0 < Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.entry v.system v.W 0 0)
    (hseed : W₀.seed = Speed.Depth.Radial.Magnetic.Word.Seed.physical v hρ ht)
    (hup : FieldChart t J W₀ D Y (M+1) μ x)
    (hc : FieldChart t J W₀ D Y M μ x) (hn : n ≤ M)
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {τ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize ψ f = Jet.project n (specialize τ f))
    (hp : 0 < u)
    (hA : Agreement a (Cylinder.observation S.protect hp S.region.small S.η X.o U)
      (X.F.widen μ.val S.η.val ∘ (J.move ∘ x)) ψ)
    {he : Outer v} {z : Level s he 3} (π : Projection z) (w : Letter.Period.Neutral s)
    {u₁ : Fin r → Jet ℂ n} (hu : Moves a (M+1) w τ u₁)
    (hlaw : Axis.Mixed.Laws π w W₀.spectrum W₀.seed W₀.ratio
      (Selection.Return.Local.Response.lower a (M+1) τ))
    {N : ℕ} {G : Fin r → (↥(box N) → A × Tag.Bits) → MvPowerSeries (Fin r) ℝ}
    (hG : Seeded a (M+1) w W₀.spectrum N G)

open NonGaussian (betaChi)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

variable {ν : Collision.State} {S₀ : LatticeFamily} {g₀ : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf₀ : g₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g₀) (hΔ : Δ < 1)
    (hcub : W₀.seed.Cubic) (c₁ : ℝ)
    (hs : Calibration.Stationary.Stable S (Initial.Orbit.project (bits ρ)) V₀
      (Recovery.Local.Start.initial (X.atWidth S.η hθ).h X.c c₁ Δ) U)
    {b₁ : ℕ} (hperiod : X.F.period = (3:ℝ)^b₁)

local notation "obs" => Cylinder.observation S.protect hp S.region.small S.η X.o U

include hf hd hg hσ hj hB hk hρ hw hθ ho hm hclear hrow hU ht hseed hup hc heq hA
    hν hS hf₀ hQ hΔ hcub hs hperiod

include hu hlaw hG H h c hb hn

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 5200 in
theorem FieldChart.pair {q₀ : ℝ} {a₀ : Spacing}
    (ha : Recovery.Seed.Aperture X.F u₀ q₀ u (width m:ℝ)⁻¹ (width m) a₀)
    (i : Letter.Pattern (A × Tag.Bits)) (B : Module.Dual ℝ (Jet ℂ n)) :
    B (RealJet.dot n (τ (a.eval (M+1) (Letter.Center.Test.words v.estimates s.dynamics.Q i)))) =
      B (RealJet.dot n (τ (read a.drift (M+1) (Recovery.observed obs ζ i)))) := by
  have C := FieldChart.observed t J W₀ hf hd hg hσ hj hB hk hρ S hw hθ ho hm hclear hrow hc hn ψ
  have C' := FieldChart.observed t J W₀ hf hd hg hσ hj hB hk hρ S hw hθ ho hm hclear hrow
    hup (Nat.succ_le_succ hn) τ
  obtain ⟨V,hD,hV⟩ := FieldChart.profile t J W₀ hν hS hf₀ hQ hΔ hf hup hw hθ h c hcub hj hB
    hn heq π w hu
  obtain ⟨e₀,ha₀⟩ := ha.grid
  have hr := (ha.margin.inner.trans ha.margin.outer).le
  have hX : Samples (localJet S H (bits ρ) hn ψ ζ (U ∘ ζ)) (box N)
      (combine a (M+1) τ u₁ G) h j e₀ a₀ (width m:ℝ)
      (exteriorRead hn ψ h.fit.one S.region.small S.η X.o ζ) V := by
    intro _ _ T
    exact FieldChart.lattice t J W₀ hf hd hg hσ hj hB hk hρ S hw hθ ho hm hclear hrow
      hU H h c hr ht hseed hc hn heq hp hA π w hu hlaw hG hV e₀ a₀ ha₀ T
  have h₀ : (width m:ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ ((by norm_num : (1:ℝ) ≤ 2).trans v.wide.le)
  let T := Recovery.Local.Link.physical t J W₀ hn ψ hf hc.1 hw (X.atWidth S.η hθ).h
  obtain ⟨hl,ho'⟩ := odd_ratio hperiod X.large
  exact Recovery.Full.Step.join_response a H C C' hU h c (X.atWidth S.η hθ).h X.c T c₁
    hs hb ha (Recovery.Full.Step.grid_bound S) h₀ hB (t := e₀) ha₀ hρ i B hA heq hu hG hX hD
    (ratio_three hperiod) ho' hl

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
