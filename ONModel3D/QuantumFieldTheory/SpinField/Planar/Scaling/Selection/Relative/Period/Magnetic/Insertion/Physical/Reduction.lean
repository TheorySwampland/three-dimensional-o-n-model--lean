module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Construct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Identity
import Mathlib.Tactic.NormNum

/-! An unloaded physical identity on every realized stationary arc
gives the width-dependent response at that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Short.Free (Fields)
open Selection.Return.Local (Level Projection)
open Selection.Return.Local.Response (Moves)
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

open MvPowerSeries
open Flow.Mark (gram)
open Selection.Return.Local.Response (exists_moves)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Magnetic.Germ (specialize sample)

variable [Nonempty κ] {ν : Collision.State} {L : LatticeFamily} {j : RealTest}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {b : Book κ} {X : Family → MvPowerSeries (Fin r) ℝ}

def IdentityAt (D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ))
    (X : Family → MvPowerSeries (Fin r) ℝ) : Prop :=
  ∀ {η : Wide} {h : Slot.Room F (1/3) η (F.ratio.val^3)}
      {x : (Fin r → ℝ) → Table.Map F.Tone} {n : ℕ} {hn : n ≤ M}
      {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
      {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
      (t : Station p w U hn φ ψ h G x W), t.Printed D X → t.Identity X

theorem reduce_to_station (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hL : IsRawField L)
    (hj : j ≠ 0) (hQ : Q ∈ clusterLaws ν L j) (ha : Selection.Return.Local.Smooth.Available s)
    (c : Slot.Placement F (1/3)) (d : G.PeriodData)
    (S : (τ → ℝ) →L[ℝ] κ → ℝ) (hs : G.spread = Network.Flow.Frame.array S)
    (boundary : Boundary Q Δ F N V b)
    (heq : F.ends = b.ends) (hd : ∀ y, gram F U.form (D y) = y)
    (hp : b.Printed U.form D F X) (hm : Flow.Room.Spacious F N F.bound)
    (hr : ∀ {η : Wide} (h : Slot.Room F (1/3) η (F.ratio.val^3))
      {x : (Fin r → ℝ) → Table.Map F.Tone}, AnalyticAt ℝ x 0 → x 0 = F.slice o η.width →
      (∀ i, sample a.drift M (fun z => x z i) = reduce a.drift M (Print.scaled F X η.val i)) →
      Recorded w U h G x W c S)
    (hi : IdentityAt p w U G W D X) :
    Flow.Joint.Arc.Bare G a.drift a.inverse X M W := by
  apply Flow.Joint.Density.Unscaled.bare
  intro η _ hη x hx hx₀ ht n hn φ ψ hf
  let h : Slot.Room F (1/3) η (F.ratio.val^3) :=
    ⟨boundary.valid.fit,by norm_num,le_rfl,hη.le,pow_pos F.ratio.property _,le_rfl⟩
  obtain ⟨u,hu⟩ := exists_moves a (M+1) w hν hL hj hQ he ha (Nat.succ_le_succ hn) ψ
  have hmoves : Moves a (M+1) w ψ (velocity a ψ) := by
    rw [speed w ψ u hu]
    exact hu
  obtain ⟨t,hb,hd'⟩ := construct p w U hn φ ψ h G x W c d S hs boundary heq hd hp
    hm hx hx₀ ht (hr h hx hx₀ ht) hf hmoves
  exact hi t ⟨hd,by rw [hb]; exact hp,hd'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
