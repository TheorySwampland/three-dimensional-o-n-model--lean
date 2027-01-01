module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Central

/-! The cubic reading on the higher priced chart agrees with the physical density on every ordinary remote family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M

open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic.Short.Free (Fields)
open Magnetic.Germ (sample specialize)
open Network.Flow (Family Wide)
open Network.Flow.Mark.Book (Remote)
open Network.Flow.Slot (Mass Room)
open scoped Matrix

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} (U : Fields a α) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (u : Fin r → Jet ℂ n) {κ : Type} {F : Network.Flow.Frame κ} {η : Wide} {q : ℝ}
local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "E₀" => Short.Cubic.embedding (J := Q₀) M U π₀ w


open Network.Flow.Joint.Change (localColumn)
open Network.Flow.Slot (pairing)
open Network Network.Flow
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {o : F.Tables} {T : Network.Flow.Family → ℝ}
    {s₀ : F.Solvable ι N r o T} (d : s₀.PeriodData)
    {G : Network.Flow.Frame κ} {o' : G.Tables} {δ γ τ : ℝ}
    (h : Room F q η (F.ratio.val^3)) (h' : Room G δ η (F.ratio.val^3))
    (p₀ : Flow.Slot.Placement F q) (p₁ : Flow.Slot.Placement G δ)
    (hτ : 1 ≤ τ)
    (D : (ι → ℝ) →L[ℝ] κ → ℝ)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem transfer_remote (hp : G.period = F.period) (hl : G.long = F.long)
    (ha : G.protect = F.protect) {O : Family} (hO : Remote G O) : Remote F O := by
  cases F
  cases G
  dsimp only at hp hl ha
  subst_vars
  exact ⟨hO.legal,hO.tuned,hO.clear⟩

variable {x : (Fin r → ℝ) → Table.Map F.Tone} {x' : (Fin r → ℝ) → Table.Map G.Tone}
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width) (hx' : AnalyticAt ℝ x' 0)
    (hp : G.period = F.period) (hl : G.long = F.long)
    (ha : G.protect = F.protect) (hend : G.ends = F.ends)
    (hm : ∀ z, Matches τ η o o' (x z) (x' z))
    (W : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M))

include heq d hx hx₀ hx' hp hl ha hend hm h p₀ in
theorem calibrated_column
    (hr : ∀ O : Family, Mark.Exterior O → Remote F O →
      ∀ y : Fin r → Q₀,
      (fun j => sample a.drift M (fun z =>
        pairing h.fit.one h.upper η O o (x z)
          (localColumn s₀ h p₀ D (x z) (Pi.single j 1)))) ⬝ᵥ (W *ᵥ y) =
        Short.Cubic.row (J := Q₀) M U π₀ O ⬝ᵥ (E₀ *ᵥ y)) :
    Recognizes p w U u ψ (exteriorRead hn φ h'.fit.one h'.upper η o' x')
      (column hn φ W (fun j z => replica h' p₁ hτ s₀ D (x z) (Pi.single j 1)) u) := by
  have ht : Room G δ η (G.ratio.val^3) :=
    ⟨h'.fit,h'.upper,h'.lower,h'.width,pow_pos G.ratio.property 3,le_rfl⟩
  refine central p w U hn heq u ht o' hx' W (fun j =>
    Flow.analytic_apply ((replica_analytic h' p₁ hτ s₀ D d).comp_of_eq hx hx₀)
      analyticAt_const) (fun O ho hO y => ?_)
  simp_rw [fun z => replica_read h h' p₀ p₁ hτ s₀ D hp hl hend (hm z) ho.1]
  exact hr O ho (transfer_remote hp hl ha hO) y


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
