module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Solve


/-! Read the common pair subtraction at the original unit, including the offset from the aligned shell system. -/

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
local notation "H₁" => Chain.scaled b.sheet.book F₁ b.sheet.dual d (Chain.pulse K₁) F
local notation "I₁" => Chain.field b.sheet.book F₁ b.sheet.dual d (Chain.pulse K₁) F
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ ξ₁

open Flow.Joint.Density (ContactData RemoteData)
open Flow.Joint.Density.Annulus (Total total remote far outer socket)
open UniqueCFT.Rigidity.Profile (Vector)
open Module
open QFTInfra.Foundation (radius)
open Letter.Period.Magnetic.Short (locations)
open Flow.Mark (Interior)
open Flow.Room (ClearAt Enclosure)
local notation "C₀" => Flow.Joint.Density.Annulus.close
local notation "T₀" => Flow.Joint.Density.Annulus.plain
local notation "B₀" => (χ) F.ratio.val
local notation "e₀" => (χ) (Subtype.val (F.finer N.soft))
variable {θ : Vector → Jet ℂ n}
    (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ (velocity a ψ) θ)
local notation "m₀" => total (band 0 F.ratio.val⁻¹ 1) θ

open Flow.Motor (standard)
open Flow.Mark (moment)
open Selection.Return.Local.Response (jetGroup jetSpace jetComplete)
attribute [local instance] jetGroup jetSpace jetComplete
open Filter MeasureTheory
open scoped Topology
open Flow.Joint.Density (normal_read result)
open Flow.Joint.Density.Actual (Aligned)

local notation "O₀" => Prod.fst (standard F N)
local notation "X₀" => row (π₁) (T₁) (Flow.Joint.Density.read o η x a.drift M G.motor.drift)
local notation "A₀" => Flow.Joint.Density.result a.drift M (π₁) (T₁) η x G.motor.raw (standard F N)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
private theorem offset (F : Network.Flow.Frame κ) (N : Tuning κ) (j : ℕ) :
    Clip.width F N (j+N.apart) = Clip.width F N j * (F.finer N.apart).val^F.long := by
  rw [Clip.width,Clip.width,pow_add _ j N.apart,mul_inv,← mul_assoc]
  change _ * ((F.period^F.long)^N.apart)⁻¹ = _ * ((F.period^N.apart)⁻¹)^F.long
  rw [← pow_mul,inv_pow,← pow_mul,mul_comm F.long]

variable [Nonempty κ] {δ : Jet ℂ n} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}

include b d hl hθ in
theorem drift (ha : Aligned F N (F₁) I₁ (e₀) m₀ δ)
    (hd : Δ < 1) (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (hS : IsRawField S₀) (hg : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g)
    (hr : ∀ μ : Dual ℝ J, Tendsto (fun j : ℕ =>
      μ ((∫ y, clipped p w U ψ ξ₁ O₀ (Clip.width F N j) y) -
        (O₀).1 • ((j • m₀ + δ) * (R₁ O₀)))) atTop (𝓝 (μ (A₀)))) :
    Tendsto (fun j : ℕ => (1/2:ℝ) • pairTest p w U ψ ξ₁ (Clip.width F N j) - j • m₀)
      atTop (𝓝 ((X₀) + δ)) := by
  have hu := b.actual d hl
  have hv : normal_read a.drift M (π₁) (T₁) G.motor η x = m₀ := by
    change Flow.Joint.Density.colors a.drift M (π₁) (T₁) η x G.motor.near 0 (.inr 0) = _
    rw [hu.point_solution (b.contact_data d hl hθ) ha,Sum.elim_inr,Pi.single_apply,ite_eq_left rfl]
  rw [Flow.Joint.Density.drift a.drift M (π₁) (T₁) G.motor b.sheet.analytic b.base hu.ample,hv]
  have hy := b.standard_couple
  rw [hy.1] at hr
  have hword := hard_word p w U b.moves hd hν hS hg hQ (Nat.succ_le_succ hn)
    (Drift.couple_interior (F.finer N.apart))
  exact Drift.normalize (G := fun t => ∫ y, clipped p w U ψ ξ₁ O₀ t y)
    (F := pairTest p w U ψ ξ₁) (x := A₀) (m := m₀) (δ := δ) (Nat.pos_of_ne_zero F.long_pos)
    (Clip.width_limit F N) (F.finer N.apart).property (offset F N)
    hy.2 (b.pair_shift hl) hword hr

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
