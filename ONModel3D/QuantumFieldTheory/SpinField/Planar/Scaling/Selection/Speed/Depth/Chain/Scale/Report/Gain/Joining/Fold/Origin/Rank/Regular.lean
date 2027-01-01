module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Joint

/-! A regular pole of the observed panel determines the full real column at its base point. -/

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

open Flow.Joint.Change (array realArray solution weightedPanel)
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
    (hf : Flow.Fit F) (hd : F.ratio.val^1 = (width m:ℝ)^F.long)

local notation "Q₀" => Separated.Quotient Z M
local notation "σ₀" => Separated.residue (M := M) hz
local notation "C₀" => panel (J := Q₀) F (u.read (J := Q₀) M φ) D hD
local notation "C₁" => weightedPanel («R» := Q₀) C₀ (F.ratio.val^3)
local notation "P₀" => realArray Z M P
local notation "S₀" => realArray Z M S
local notation "Z₀" => realArray Z M d.project

include hf hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem regular (hσ : ∀ y, σ₀ (φ y) = ρ y) (hc : u.seed.Cubic) (hs : ∀ y, P (S y) = y)
    (he : Pole.Enclosed (J := Q₀) C₀ (Flow.Mark.Group.coeff Q₀ S) (Flow.Mark.Group.coeff Q₀ P))
    (hi : ColumnFix (J := Q₀) C₀ S)
    {A₀ T₀ : Matrix (Fin r) (Fin r) Q₀}
    (hT : Pole.Regular (J := Q₀) σ₀ 1 Z₀ (Pole.step C₁ (Pole.row C₁ P₀) S₀)
      (array Z M (solution G η ∘ x)) A₀ T₀) :
    ∃ W : Matrix (Fin r) (Fin r) ℝ, IsUnit W ∧
      (P₀).map σ₀ * (bank M u ρ F * embedding M u ρ w) =
        (array Z M (solution G η ∘ x)).map σ₀ * W := by
  let _ := Pole.finite Z M
  have he' : Pole.Enclosed (J := Q₀) C₀ S₀ P₀ := by
    rw [real_coeff,real_coeff]
    exact he
  have hi' : ∀ y g, Flow.Mark.Group.action Q₀ g ((C₀).F (S₀ *ᵥ y)) =
      (C₀).F (S₀ *ᵥ y) := by
    rw [real_coeff]
    exact hi
  have ht := transfer (D := D) (F := F) (J := Q₀) (p₀ := 1) (l := F.long)
    (U := array Z M (solution G η ∘ x)) (A₀ := A₀) (T₀ := T₀)
    M u φ
  refine ht ?_ P₀ S₀ Z₀ hf one_pos (Nat.pos_of_ne_zero F.long_pos) hd w σ₀ hσ
    hc (real_retract (P := P) («S₀» := S) Z M hs) ?_ ?_ ?_
  all_goals assumption

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
