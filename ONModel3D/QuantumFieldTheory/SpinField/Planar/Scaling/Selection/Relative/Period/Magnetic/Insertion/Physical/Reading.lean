module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Joint

/-! Only the ordinary exterior tests and the common period
relation will be used from the marked cubic chart. -/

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
open Flow.Joint.Change (realArray)
open Flow.Mark (view)
local notation "Q₀" => Separated.Quotient a.drift M
local notation "π₀" => Separated.project a.drift M

variable (c : Slot.Placement F (1/3)) (S : (τ → ℝ) →L[ℝ] κ → ℝ)

structure Recorded : Prop where
  period : ∃ l : ℕ, 0 < l ∧ ∃ B, array a.drift M (power G η ∘ x) * B = 1 ∧
    B^l * W = W * (1 + a.measured M w.increment)^F.long
  exterior : ∀ O, Flow.Mark.Exterior O → Book.Remote F O → ∀ y : Fin r → Q₀,
    localRead G h c S x a.drift M O ⬝ᵥ (W *ᵥ y) =
      Short.Cubic.row («J» := Q₀) M U π₀ O ⬝ᵥ
        (Short.Cubic.embedding («J» := Q₀) M U π₀ w *ᵥ y)

variable (d : G.PeriodData) (P : (κ → ℝ) →L[ℝ] τ → ℝ)
    {D : Module.End (Separated.Quotient a.drift M) (κ → Separated.Quotient a.drift M)}
    {b : Book κ} {l : ℕ}

local notation "W₀" => Short.Cubic.basis («J» := Q₀) M U π₀ (realArray a.drift M P)
  (realArray a.drift M d.project) w F

theorem read_chart (hl : 0 < l)
    (hr : Short.Cubic.Identified («J» := Q₀) (κ := κ) (τ := τ) (F := F) (D := D)
      M U w π₀ (realArray a.drift M P) (realArray a.drift M d.project) b l
      (array a.drift M (power G η ∘ x)) (1 + a.measured M w.increment)
      (localRead G h c S x a.drift M)) :
    Recorded w U h G x (W₀) c S := by
  refine ⟨⟨l,hl,hr.2.1⟩,fun O hO hR => ?_⟩
  have ht₁ := b.socket_plain («J» := Q₀) (F := F) (U.jet M) D h.fit hR hO.1
  have ht₂ := Short.Cubic.paired_word («J» := Q₀) (φ := Separated.project a.drift M) M U O hO
  refine hr.2.2 O hR (view (U.jet M) O) (Short.Cubic.row («J» := Q₀) M U π₀ O) ?_ ?_
  · exact ht₁
  exact ht₂

variable {x} (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)

open Recovery.Seed (column column_analytic expand_vector)
open Flow.Joint.Change (localColumn)

include d hx hx₀ in
theorem column_pair (O : Family) :
    pair (P₁ O)
      (Recovery.Seed.column hn φ W (fun j t => localColumn G h c S (x t) (Pi.single j 1)) ξ₁) =
        row ((realForm n).val.comp (Separated.evaluate hn φ)) ((Separated.along hn φ).mapMatrix W *ᵥ ξ₁) (localRead G h c S x a.drift M O) := by
  rw [exteriorRead,Recovery.Seed.column,expand_vector hn φ (column_analytic h o hx d c S hx₀)
    ((Slot.pairing_analytic h.fit.one h.upper η O o _).comp hx)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
