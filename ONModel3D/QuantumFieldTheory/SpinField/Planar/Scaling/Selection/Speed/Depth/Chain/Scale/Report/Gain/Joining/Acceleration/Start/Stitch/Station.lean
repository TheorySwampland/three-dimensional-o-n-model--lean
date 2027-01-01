module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Established

/-! Use the printed inverse and the original mixed magnetic scalar to identify the actual physical jet. The same coordinate and velocity are retained for all charts and graph sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Letter.Period Letter.Period.Magnetic Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Physical (Station)
open Letter.Period.Magnetic.Insertion.Tree (Template)
open Letter.Period.Magnetic.Insertion.Weak (Approach)
open Magnetic.Germ (specialize)
open Spherical.Mixed (Graph)
open UniqueCFT.Rigidity.Profile (Vector)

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


set_option maxHeartbeats 2600000

set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

variable {p w U hn φ ψ h G x W}
    (b : Station p w U hn φ ψ h G x W)
    (D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ))
    {X : Family → MvPowerSeries (Fin r) ℝ}

local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1)
  (Selection.Return.Local.Response.lower a (M+1) ψ)
local notation "Ψ" => Selection.Return.Local.Pair.jetRead a (M+1) ψ
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "D₁" => Matrix.of (fun i j => -Jet.dot n (specialize ψ (Book.entry D i j)))

def clippedTest (c : ℕ → J) (j : ℕ) (y : Vector) :=
  Clip.test (Clip.charge F N j y) (F₁) (Chain.pulse K₁ y) (c j)

def inverseTest (y : Vector) : Matrix κ κ J :=
  Matrix.of fun i j => Clip.unitTest F N Network.Flow.Frame.unit y •
    (-Jet.dot n (specialize ψ (Book.entry D i j)))

def corrected (c : ℕ → J) (g : Graph) (s : Spherical.Atlas.Space) (j : ℕ) (y : Vector) :=
  let K := clippedTest (p := p) (w := w) (U := U) (ψ := ψ) (F := F) (N := N) c j y
  let T := inverseTest (ψ := ψ) (F := F) (N := N) D y
  let t := output b.sheet.book b.sheet.dual T b.sheet.form K F g s (Spherical.Atlas.chart s y)
  let r := Template.read b.sheet.form K
  r.root t + ∑ m ∈ Flow.Room.markSet g.word, r.edge t m

variable {D b} (ht : b.Printed D X)
include ht

theorem corrected_limit (c : ℕ → J)
    (hk : ∀ t, Approach Set.univ
      (fun j y => clippedTest (p := p) (w := w) (U := U) (ψ := ψ) (F := F) (N := N) c j y t)
      (Clip.derivative (U.read (M+1) Ψ) t))
    (g : Graph) (s : Spherical.Atlas.Space) :
    Approach Set.univ (corrected b D c g s)
      (Jet.dot n (specialize ψ (g.value s b.sheet.book U.form D F))) := by
  let d := Print.change (specialize ψ).toRingHom D
  have hd : Letter.Period.Magnetic.Insertion.Tree.Route.Dual d b.sheet.dual (D₁) := by
    constructor
    · intro i j
      rw [ht.dual,Print.change_entry]
      unfold d
      rw [Print.change_entry]
      exact b.agrees _
    intro i j
    unfold d
    rw [Print.change_entry]
    rfl
  have hv : specialize ψ (g.value s b.sheet.book U.form D F) =
      g.value s b.sheet.book (U.read (M+1) Ψ) d F :=
    graph_aligned b.sheet.book s (U.aligned (M+1) Ψ) F g D
  rw [hv]
  exact graph_limit b.sheet.book s F g b.adjacent hd hk
    (K := clippedTest (p := p) (w := w) (U := U) (ψ := ψ) (F := F) (N := N) c)
    (T := fun _ => inverseTest (ψ := ψ) (F := F) (N := N) D)
    (fun _ _ => Approach.fixed (Clip.unit_total F N Network.Flow.Frame.unit _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
