module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Drift.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Drift.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Standard


/-! The two point gauge cancels the exact weight of the pair used to read the drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Short.Free (Fields)
open Selection.Return.Local (Level Projection)
open Selection.Return.Local.Response (Moves lower)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Magnetic.Recovery (Values pair exteriorRead)
open Flow.Mark (Book)
open Flow.Joint.Density (row localRead Gauged read Moved)
open Flow.Joint.Change (power array)
open scoped Matrix Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Neutral s)
    {α : ℝ} (U : Fields a α) {n M : ℕ} (hn : n ≤ M)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Family → ℝ}
    {η : Wide} (h : Slot.Room F (1/3) η (F.ratio.val^3))
    (G : F.Solvable τ N r o V) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M))

local notation "J" => Jet ℂ n
local notation "ξ₁" => velocity a ψ
local notation "P₁" => exteriorRead hn φ h.fit.one h.upper η o x

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024


variable {p w U hn φ ψ h G x W}

namespace Station

variable (b : Station p w U hn φ ψ h G x W)


local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1) (lower a (M+1) ψ)
local notation "φ₁" => Selection.Return.Local.Pair.jetRead a M φ
local notation "χ" => (Φ) ∘ U.charge (M+1)
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "D₁" => b.sheet.dual
local notation "R₁" => Flow.Joint.Density.word a.drift M (π₁) o η x
open Flow.Mark (Space)
open Letter.Period.Magnetic.Germ (specialize)

open Flow.Joint.Density (Closes Refines)
open Flow.Room (Terminal focus)
open Letter.Period.Magnetic.Axis.Mixed (Laws)
variable (d : Matrix κ κ (Jet ℂ n))
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a (M+1) ψ))
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ ξ₁

open Flow.Motor (standard)
open Flow.Mark (moment)
open Selection.Return.Local.Response (jetGroup jetSpace jetComplete)
attribute [local instance] jetGroup jetSpace jetComplete
open Filter MeasureTheory
open scoped Topology

local notation "O₀" => Prod.fst (standard F N)
local notation "Z₀" => (π₁) (Flow.Joint.Density.read o η x a.drift M G.motor.link ())
local notation "Y₀" => Jet.project n (specialize ψ (moment U.form O₀))

variable [Nonempty κ]

include b in
theorem standard_couple :
    R₁ O₀ = Y₀ ∧ Z₀ ^ 2 * (Y₀) = 1 := by
  have hh := b.ample.ample.margins.standard h.fit
  have hw := hh.proper
  have ht : Y₀ = moment (F₁) O₀ := (U.aligned (M+1) Φ).moment _
  rw [ht,b.sheet.book.state_eq (F₁) b.sheet.dual b.lower_print hw.legal hw.tuned,
    b.sheet.book.plain (F₁) b.sheet.dual h.fit hw.legal (Network.Flow.Frame.couple_plain _ _)]
  refine ⟨rfl,?_⟩
  have hs : U.Scales (M+1) Φ :=
    Recovery.Local.Link.scales U (hn.trans (Nat.le_succ M)) (lower a (M+1) ψ)
  rw [b.lower_gauge.link (s := G) b.paid]
  change (Φ (U.charge (M+1) (F.period^N.apart)))^2 *
    moment (F₁) (Network.Flow.Frame.couple (F.finer N.apart) (F.finer N.apart)) = 1
  rw [U.couple (M+1) Φ hs,← pow_two,← mul_pow,mul_comm,← map_mul]
  change Φ (U.charge (M+1) (F.period^N.apart)⁻¹ * _) ^ 2 = _
  rw [U.charge_inv (M+1) _ (pow_pos F.period_pos _),map_one,one_pow]

include b hl in
theorem pair_shift :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Z₀ ^ 2 * (∫ y, clipped p w U ψ ξ₁ O₀ t y) =
      pairTest p w U ψ ξ₁ (t * (F.finer N.apart).val) := by
  rw [b.lower_gauge.link (s := G) b.paid]
  have ht := Drift.clipped_pair p w U b.moves hl (F.finer N.apart)
  simpa only [standard,Network.Flow.Frame.finer,inv_inv,Function.comp_apply] using ht

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
