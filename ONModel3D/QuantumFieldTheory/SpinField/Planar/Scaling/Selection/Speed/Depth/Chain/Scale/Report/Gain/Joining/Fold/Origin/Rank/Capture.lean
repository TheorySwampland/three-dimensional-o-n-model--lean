module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Attached

/-! The captured pulse section identifies the entire folded bank with the physical solution in an invertible basis. -/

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

set_option maxHeartbeats 1700000 in
theorem capture (σ : J →ₐ[ℝ] ℝ) (hσ : ∀ y, σ (φ y) = ρ y) (hc : u.seed.Cubic)
    (hs : ∀ y, P *ᵥ R₀ *ᵥ y = y)
    (he : Pole.Enclosed C₀ R₀ P)
    (hi : ∀ y g, Flow.Mark.Group.action J g ((C₀).F (R₀ *ᵥ y)) =
      (C₀).F (R₀ *ᵥ y))
    {U : Matrix ι (Fin r) J} {A₀ T₀ : Matrix (Fin r) (Fin r) J}
    (g : Pole.Regular σ p₀ Z (Pole.step C₁ (Pole.row C₁ P) R₀) U A₀ T₀) :
    IsUnit W₀ ∧ P * (bank M u φ F * embedding M u φ w) = U * W₀ := by
  obtain ⟨N,hN⟩ := g.nil
  obtain ⟨E,hE⟩ := inputs M u φ hD P R₀ hf w σ hσ hN hc hs he hi
  let x (j : ι) := Pole.trigger C₀ R₀ j
  let z (j : ι) (n : ℕ) := P *ᵥ bank M u φ F *ᵥ wave M u φ F.ratio p₀ l n ((C₀).F (x j))
  have h (j) : Pole.Capture C₁ R₀ P p₀ (Pole.trigger C₁ R₀ j) (z j) :=
    panel_capture M u φ hf hp hl hd hD P R₀ _ (Pole.trigger_symmetry C₀ R₀ P hs he j)
  have h₀ (j) : Z *ᵥ z j 0 = W₀ *ᵥ E.col j := by
    unfold z x
    rw [wave_zero,hE,basis_apply]
  obtain ⟨hw,R₁,hR⟩ := Pole.pulse_section g h hs (weighted_closed M u φ hD P R₀ he) h₀
  have h₁ : (P * (bank M u φ F * embedding M u φ w)) * E = (U * W₀) * E := by
    ext i j
    have hv := (h j).observe g (h j).critical g.decay g.equation
    rw [h₀] at hv
    unfold z x at hv
    rw [wave_zero,hE,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,
      Matrix.mulVec_mulVec] at hv
    exact congrFun hv i
  refine ⟨hw,?_⟩
  have heq := congrArg (· * R₁) h₁
  rwa [Matrix.mul_assoc _ E,Matrix.mul_assoc _ E,hR,Matrix.mul_one,Matrix.mul_one] at heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
