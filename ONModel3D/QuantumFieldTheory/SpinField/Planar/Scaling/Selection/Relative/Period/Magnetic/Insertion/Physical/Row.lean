module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Facing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Link

/-! Read the correction to the dual in the motor by differentiating
the stationary inverse between precisely the same endpoint patterns. -/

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

open Magnetic.Germ (specialize)
open Flow.Joint.Density (link_row)

variable {p w U hn φ ψ h G x W} [Nonempty κ]
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Family → MvPowerSeries (Fin r) ℝ}
    {t : Station p w U hn φ ψ h G x W}

local notation "Pairs" => Fin F.ends.count × Fin F.ends.count

theorem Station.Printed.link_row (ht : t.Printed D X)
    (hp : ∀ q : Pairs, Flow.Joint.Density.result a.drift M ((realForm n).val.comp (Separated.evaluate hn φ)) ((Separated.along hn φ).mapMatrix W *ᵥ ξ₁) η x G.motor.answer (Motor.facing F N q) =
      Jet.dot n (specialize ψ (X (F.bridge q.1 q.2 0)))) (q : Pairs) :
    Flow.Joint.Density.result a.drift M ((realForm n).val.comp (Separated.evaluate hn φ)) ((Separated.along hn φ).mapMatrix W *ᵥ ξ₁) η x G.motor.linkRow q =
      Chain.clamp F (fun i j => -Jet.dot n (specialize ψ (Book.entry D i j))) q := by
  have he (i j : κ) : Book.entry t.sheet.dual i j =
      Jet.project n (specialize ψ (Book.entry D i j)) := by
    rw [ht.dual,Print.change_entry]
    exact t.agrees _
  rw [clamp_dot h.fit t.sheet.placement ht.words (specialize ψ) ht.inverse t.sheet.dual he,
    Flow.Joint.Density.link_row a.drift M _ _ G.motor t.sheet.analytic t.base q t.ample.ample]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [hp]
  exact congrArg (· * _) (congrArg₂ (· * ·) (t.clamp (q'.1,q.2)) (t.clamp (q.1,q'.2)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
