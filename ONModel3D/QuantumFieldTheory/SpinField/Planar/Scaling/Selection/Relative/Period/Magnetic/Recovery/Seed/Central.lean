module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Column

/-! The same linear combination of local cubic columns gives the prescribed velocity in every ordinary exterior test. -/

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


def Recognizes (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    (P : Probes n F q) (V : Values n (Mass F q)) : Prop :=
  ∀ O : Family, Network.Flow.Mark.Exterior O → Remote F O →
    pair (P O) V = Insertion.density p w U ψ u O 0

variable (h : Room F q η (F.ratio.val^3)) (o : F.Tables)
    {x : (Fin r → ℝ) → Network.Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0)
    (W : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M))
    {f : Fin r → (Fin r → ℝ) → Mass F q}

include heq hx in
theorem central (hf : ∀ j, AnalyticAt ℝ (f j) 0)
    (hr : ∀ O : Family, Network.Flow.Mark.Exterior O → Remote F O →
      ∀ y : Fin r → Q₀,
      (fun j => sample a.drift M (fun t =>
        Network.Flow.Slot.pairing h.fit.one h.upper η O o (x t) (f j t))) ⬝ᵥ (W *ᵥ y) =
        Short.Cubic.row (J := Q₀) M U π₀ O ⬝ᵥ (E₀ *ᵥ y)) :
    Recognizes p w U u ψ (exteriorRead hn φ h.fit.one h.upper η o x)
      (column hn φ W f u) := by
  intro O ho hd
  rw [exteriorRead,column,expand_vector hn φ hf
    ((Network.Flow.Slot.pairing_analytic h.fit.one h.upper η O o _).comp hx)]
  exact Insertion.along_density p w U hn heq u ho (hr O ho hd)

open Network.Flow.Joint.Change (localColumn localColumn_analytic)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {τ : Type} [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Network.Flow.Tuning κ} {ν : Family → ℝ}
    {G : F.Solvable τ N r o ν} (d : G.PeriodData)
    (p₀ : Network.Flow.Slot.Placement F q) (S₀ : (τ → ℝ) →L[ℝ] κ → ℝ)
    (hx₀ : x 0 = F.slice o η.width)

include d hx₀ hx in
theorem column_analytic (j : Fin r) :
    AnalyticAt ℝ (fun y => localColumn G h p₀ S₀ (x y) (Pi.single j 1)) 0 :=
  Network.Flow.analytic_apply ((localColumn_analytic h p₀ S₀ d).comp_of_eq hx hx₀)
    analyticAt_const

include heq d hx₀ hx in
theorem physical_column
    (hr : ∀ O : Family, Network.Flow.Mark.Exterior O → Remote F O →
      ∀ y : Fin r → Q₀,
      (fun j => sample a.drift M (fun t =>
        Network.Flow.Slot.pairing h.fit.one h.upper η O o (x t)
          (localColumn G h p₀ S₀ (x t) (Pi.single j 1)))) ⬝ᵥ (W *ᵥ y) =
        Short.Cubic.row (J := Q₀) M U π₀ O ⬝ᵥ (E₀ *ᵥ y)) :
    Recognizes p w U u ψ (exteriorRead hn φ h.fit.one h.upper η o x)
      (column hn φ W (fun j t => localColumn G h p₀ S₀ (x t) (Pi.single j 1)) u) :=
  central p w U hn heq u h o hx W (column_analytic h o hx d p₀ S₀ hx₀) hr


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
