module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Motor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Gauged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Spacious

/-! Data for testing a single motion on a calibrated table. Both an ordinary
and a higher cutoff give the same family of column and gauge equations. -/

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

structure Station where
  sheet : Recovery.Local.Link.Sheet hn φ h o x
  boundary : Boundary Q Δ F N V sheet.book
  rate : sheet.rate = 1
  form : sheet.form = U.read M ((realForm n).val.comp φ)
  base : x 0 = F.slice o η.width
  ample : Flow.Room.Spacious F N F.bound
  paid : F.Paid N F.bound
  agrees : ∀ f, Germ.specialize φ f = Jet.project n (Germ.specialize ψ f)
  moves : Moves a (M+1) w ψ ξ₁
  data : G.PeriodData
  spread : (τ → ℝ) →L[ℝ] κ → ℝ
  spread_eq : G.spread = Network.Flow.Frame.array spread
  moved : Moved F ((Flow.Mark.Trace.jet a.drift M).diagram o η x)
  period : ∃ l : ℕ, 0 < l ∧ ∃ B, array a.drift M (power G η ∘ x) * B = 1 ∧
    B^l * W = W * (1 + a.measured M w.increment)^F.long
  column : Values n (Slot.Mass F (1/3))
  recognizes : Recovery.Seed.Recognizes p w U ξ₁ ψ (P₁) column
  paired : ∀ O, pair (P₁ O) column = row ((realForm n).val.comp (Separated.evaluate hn φ)) ((Separated.along hn φ).mapMatrix W *ᵥ ξ₁)
    (localRead G h sheet.placement spread x a.drift M O)
  gauged : Gauged x a.drift M ((realForm n).val.comp (Separated.evaluate hn φ))
    (((realForm n).val.comp (Separated.evaluate hn φ)) ∘ Separated.project a.drift M ∘ U.charge M) G.steady η
  dual : Flow.Joint.Density.matrixRead a.drift M ((realForm n).val.comp (Separated.evaluate hn φ)) η x G.twin = Matrix.of (Book.entry sheet.dual)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
