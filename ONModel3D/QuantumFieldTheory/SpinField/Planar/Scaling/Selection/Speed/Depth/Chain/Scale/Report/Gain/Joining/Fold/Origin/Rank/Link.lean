module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Regular

/-! Read the measured pole through a linked probe on the same finite coefficient algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank

open Critical Reference
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates Neutral)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short.Cubic
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Network
open Network.Flow.Mark (panel gram Chain)
open scoped Classical Topology Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    (M : ℕ) {α : ℝ} (u : Fields a α)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "b" => (width m:ℝ)

open Flow.Joint.Change (array realArray solution weightedPanel kernelMatrix power)
open Letter.Period
open Letter.Period.Magnetic.Germ (sample_zero)

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {G : F.Solvable ι N r o V} (d : G.PeriodData) (w : Neutral s)

variable (P : (κ → ℝ) →L[ℝ] ι → ℝ) (S : (ι → ℝ) →L[ℝ] κ → ℝ)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] Separated.Quotient Z M)
    (hz : ∀ i, constantCoeff (Z i) = 0)
    {D : DualMap κ (Separated.Quotient Z M)}
    (hD : ∀ y, gram (J := Separated.Quotient Z M) F
      (u.read (J := Separated.Quotient Z M) M φ) (D y) = y)
    {η : Flow.Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}
    {q₀ : ℝ} (h : Flow.Slot.Room F q₀ η (F.ratio.val^3))
    (p : Flow.Slot.Placement F q₀)
    (ha : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (hp : F.Paid N F.bound)
    (hd : F.ratio.val^1 = (width m:ℝ)^F.long)

local notation "Q₀" => Separated.Quotient Z M
local notation "σ₀" => Separated.residue (M := M) hz
local notation "C₀" => panel (J := Q₀) F (u.read (J := Q₀) M φ) D hD
local notation "C₁" => weightedPanel («R» := Q₀) C₀ (F.ratio.val^3)
local notation "P₀" => realArray Z M P
local notation "S₀" => realArray Z M S
local notation "Z₀" => realArray Z M d.project

include h p ha hx₀ hp hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
theorem link (hσ : ∀ y, σ₀ (φ y) = ρ y) (hφ : u.Scales (J := Q₀) M φ)
    (hc : u.seed.Cubic) (hs : ∀ y, P (S y) = y)
    (hP : G.fold = Flow.Frame.array P) (hS : G.spread = Flow.Frame.array S)
    (he : Pole.Enclosed (J := Q₀) C₀ (Flow.Mark.Group.coeff Q₀ S) (Flow.Mark.Group.coeff Q₀ P))
    (hi : ColumnFix (J := Q₀) C₀ S)
    {c : Flow.Mark.Book κ} (hc₀ : F.ends = c.ends)
    (ht : c.Printed (J := Q₀) (u.read (J := Q₀) M φ) D F ((Flow.Mark.Trace.jet Z M).diagram o η x))
    (hs₀ : Pole.Simple (fun j => Pole.realMatrix (J := Q₀) σ₀
      (kernelMatrix («R» := Q₀) C₁ P₀ S₀ j)) (Pole.realMatrix (J := Q₀) σ₀ Z₀) 1) :
    ∃ W : Matrix (Fin r) (Fin r) ℝ, IsUnit W ∧
      (P₀).map σ₀ * (bank M u ρ F * embedding M u ρ w) =
        (array Z M (solution G η ∘ x)).map σ₀ * W := by
  have hdil := Fields.dilation (J := Q₀) (φ := φ) (M := M) u hφ F.ratio
  have ht₀ := channels (κ := κ) (τ := ι) (ι := Fin r) (D := D) (G := G)
    (r := r) (l := 1) (c := c) (z := φ (u.charge M F.ratio.val⁻¹))
    d P S h p ha hx₀ hp Z M (u.read (J := Q₀) M φ) hD hz one_pos hP hS hc₀ ht hdil hs₀
  obtain ⟨T,hT⟩ := ht₀.1
  exact regular (G := G) (D := D) (η := η) (x := x) (A₀ := array Z M (power G η ∘ x)) (T₀ := T)
    M u d w P S Z φ hz hD h.fit hd hσ hc hs he hi hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
