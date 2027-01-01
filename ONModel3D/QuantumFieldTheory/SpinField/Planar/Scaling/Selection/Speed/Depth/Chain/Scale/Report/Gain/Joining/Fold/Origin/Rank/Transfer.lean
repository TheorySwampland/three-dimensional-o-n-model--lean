module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Real

/-! Apply scalar residue to the regular pole before specializing the finite coefficient algebra. -/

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

variable {J : Type} [CommRing J] [Algebra ℝ J] [FiniteDimensional ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
    {κ ι : Type} [Fintype κ] [Fintype ι] {F : Flow.Frame κ}
    {D : Module.End J (κ → J)} (hD : ∀ y, gram F (u.read M φ) (D y) = y)
    (P : Matrix ι κ J) (R₀ : Matrix κ ι J) (Z : Matrix (Fin r) ι J)
    {p₀ l : ℕ} (hf : Flow.Fit F) (hp : 0 < p₀) (hl : 0 < l)
    (hd : F.ratio.val^p₀ = (width m:ℝ)^l) (w : Neutral s)

local notation "C₀" => panel (J := J) F (u.read M φ) D hD
local notation "C₁" => Chain.weighted (panel (J := J) F (u.read M φ) D hD)
  (algebraMap ℝ J (F.ratio.val^3))
local notation "W₀" => basis M u φ P Z w F

include hf hp hl hd

set_option maxHeartbeats 1100000 in
theorem transfer (σ : J →ₐ[ℝ] ℝ) (hσ : ∀ y, σ (φ y) = ρ y) (hc : u.seed.Cubic)
    (hs : ∀ y, P *ᵥ R₀ *ᵥ y = y)
    (he : Pole.Enclosed C₀ R₀ P)
    (hi : ∀ y g, Flow.Mark.Group.action J g ((C₀).F (R₀ *ᵥ y)) =
      (C₀).F (R₀ *ᵥ y))
    {U : Matrix ι (Fin r) J} {A₀ T₀ : Matrix (Fin r) (Fin r) J}
    (g : Pole.Regular σ p₀ Z (Pole.step C₁ (Pole.row C₁ P) R₀) U A₀ T₀) :
    ∃ W : Matrix (Fin r) (Fin r) ℝ, IsUnit W ∧
      P.map σ * (bank M u ρ F * embedding M u ρ w) = U.map σ * W := by
  exact real (F := F) (P := P) (Z := Z) (U := U) M u φ σ hσ w
    (capture M u φ hD P R₀ Z hf hp hl hd w σ hσ hc hs he hi g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
