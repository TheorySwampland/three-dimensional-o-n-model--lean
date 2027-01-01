module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Paired
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A linked exterior with old marks observes the same invariant transfer, with its own linear combination of insertion rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

open Network.Flow (Family join)
open Network.Flow.Slot (shrinkBy)
open Network.Flow.Mark (Space Leg word Interior Exterior view radial)
open Free (Fields pins)
open scoped Matrix
local notation "I₃" => EnergyIndex v 3 3
variable {a} {α : ℝ} (u : Fields a α)
    {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "W" => Spin.label u.spectrum u.seed
local notation "H" => u.read M φ
local notation "χ" => u.charge M

open Network.Flow (Fit)
open Letter.Period (Neutral)
open Network.Flow.Mark (panel gram Chain)
open Recovery.Letter.Restart.Symmetry (Group3)

variable {κ ι : Type} [Fintype κ] [Fintype ι] {F : Network.Flow.Frame κ}
    {D : Module.End J (κ → J)} (hD : ∀ y, gram F (u.read M φ) (D y) = y)
    (P : Matrix ι κ J) (R₀ : Matrix κ ι J) (Z : Matrix (Fin r) ι J)
    {p₀ l : ℕ} (hf : Fit F) (hp : 0 < p₀) (hl : 0 < l)
    (hd : F.ratio.val^p₀ = (width m:ℝ)^l)
local notation "C₀" => panel (J := J) F (u.read M φ) D hD
local notation "C₁" => Chain.weighted (panel (J := J) F (u.read M φ) D hD) (algebraMap ℝ J (F.ratio.val^3))
include hf hp hl hd in
theorem external_paired (x : κ → J) {O : Space J →ₗ[J] J} {v₀ : I₃ → J}
    (ho : Paired M u φ O v₀) :
    Pole.Critical p₀ (Pole.direct C₁ (Pole.probe O) ((C₀).F x))
      (fun n _ => v₀ ⬝ᵥ wave M u φ F.ratio p₀ l n ((C₀).F x)) := by
  apply Pole.Component.critical
  apply Pole.component_pi
  intro i
  have ht (n) : Pole.direct C₁ (Pole.probe O) ((C₀).F x) n i =
      (F.ratio.val^3)^n • O ((radial J F.ratio^n) ((C₀).F x)) := by
    rw [Pole.direct,Chain.weighted_power,← map_pow,map_smul,algebraMap_smul]
    rfl
  simp only [ht]
  exact Paired.component M u φ hp hl hd ho (fill_inside hf x)

variable (w : Neutral s) [FiniteDimensional ℝ J]
local notation "W₀" => basis M u φ P Z w F

include hf hp hl hd

set_option maxHeartbeats 1400000 in
theorem attached (σ : J →ₐ[ℝ] ℝ) (hσ : ∀ y, σ (φ y) = ρ y) (hc : u.seed.Cubic)
    (hs : ∀ y, P *ᵥ R₀ *ᵥ y = y)
    (he : Pole.Enclosed C₀ R₀ P)
    (hi : ∀ y g, Network.Flow.Mark.Group.action J g ((C₀).F (R₀ *ᵥ y)) =
      (C₀).F (R₀ *ᵥ y))
    {U : Matrix ι (Fin r) J} {A₀ T₀ : Matrix (Fin r) (Fin r) J}
    (g : Pole.Regular σ p₀ Z (Pole.step C₁ (Pole.row C₁ P) R₀) U A₀ T₀) :
    IsUnit W₀ ∧ T₀^p₀ * W₀ = W₀ * motion M φ w ^ l ∧
    ∀ (O : Space J →ₗ[J] J) (t : I₃ → J), Paired M u φ O t → ∀ y : Fin r → J,
      Pole.Decays (Pole.step C₁ (Pole.probe O) R₀) →
      Pole.Resolves (Pole.step C₁ (Pole.probe O) R₀) U A₀ (Pole.probeMatrix y) →
      ∀ v₀ : Fin r → J, t ⬝ᵥ (embedding M u φ w *ᵥ v₀) = y ⬝ᵥ W₀ *ᵥ v₀ := by
  obtain ⟨N,hN⟩ := g.nil
  obtain ⟨E,hE⟩ := inputs M u φ hD P R₀ hf w σ hσ hN hc hs he hi
  let x (j : ι) := Pole.trigger C₀ R₀ j
  let z (j : ι) (n : ℕ) := P *ᵥ bank M u φ F *ᵥ wave M u φ F.ratio p₀ l n ((C₀).F (x j))
  have h (j) : Pole.Capture C₁ R₀ P p₀ (Pole.trigger C₁ R₀ j) (z j) :=
    panel_capture M u φ hf hp hl hd hD P R₀ _ (Pole.trigger_symmetry C₀ R₀ P hs he j)
  have h₀ (j) : Z *ᵥ z j 0 = W₀ *ᵥ E.col j := by
    unfold z x
    rw [wave_zero,hE,basis_apply]
  have h₁ (j) : Z *ᵥ z j p₀ = W₀ *ᵥ motion M φ w ^ l *ᵥ E.col j := by
    unfold z x
    rw [wave_period M u φ F.ratio p₀ l hp,hE,multiple_law,basis_apply]
  obtain ⟨hw,R₁,hR⟩ := Pole.pulse_section g h hs (weighted_closed M u φ hD P R₀ he) h₀
  refine ⟨hw,(Pole.period_law g h h₀ h₁ hR).symm,fun O t ho y hU hY v₀ => ?_⟩
  rw [Matrix.dotProduct_mulVec]
  refine Pole.section_ext hR ?_ v₀
  intro j
  have hv := (h j).observe g (external_paired M u φ hD hf hp hl hd (x j) ho) hU hY
  rw [h₀] at hv
  have hz := congrFun hv ()
  dsimp only [x] at hz
  rw [wave_zero,hE] at hz
  rw [← Matrix.dotProduct_mulVec]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
