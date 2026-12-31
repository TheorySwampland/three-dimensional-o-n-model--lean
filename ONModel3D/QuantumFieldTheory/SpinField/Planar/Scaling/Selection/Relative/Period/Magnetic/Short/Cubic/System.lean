module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Section
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The exact impulse columns of the weighted marked chain lie in the centered sector. All exterior probes recover their critical components from that same embedding. -/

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
theorem external (x : κ → J) {O : Family} (ho : Exterior O) :
    Pole.Critical p₀ (Pole.direct C₁ (Pole.probe (view H O)) ((C₀).F x))
      (fun n _ => row M u φ O ⬝ᵥ wave M u φ F.ratio p₀ l n ((C₀).F x)) := by
  apply Pole.Component.critical
  apply Pole.component_pi
  intro i
  have ht (n) : Pole.direct C₁ (Pole.probe (view H O)) ((C₀).F x) n i =
      (F.ratio.val^3)^n • view H O ((radial J F.ratio^n) ((C₀).F x)) := by
    rw [Pole.direct,Chain.weighted_power,← map_pow,map_smul,algebraMap_smul]
    rfl
  simp only [ht]
  exact inside_component M u φ hp hl hd (fill_inside hf x) O ho

variable (w : Neutral s)

def basis (F : Network.Flow.Frame κ) : Matrix (Fin r) (Fin r) J :=
  Z * (P * (bank M u φ F * embedding M u φ w))

theorem basis_apply (y : Fin r → J) :
    basis M u φ P Z w F *ᵥ y = Z *ᵥ P *ᵥ bank M u φ F *ᵥ embedding M u φ w *ᵥ y := by
  rw [basis,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]

theorem weighted_closed (he : Pole.Enclosed C₀ R₀ P) : Pole.Enclosed C₁ R₀ P := by
  intro y n
  have hh : (C₁).row ((C₁).F (R₀ *ᵥ y)) n =
      (algebraMap ℝ J (F.ratio.val^3))^n • (C₀).row ((C₀).F (R₀ *ᵥ y)) n := by
    rw [Chain.row,Chain.weighted_power,map_smul]
    rfl
  rw [hh,Matrix.mulVec_smul,Matrix.mulVec_smul,he y n]

include hf in
theorem inputs (σ : J →ₐ[ℝ] ℝ) (hσ : ∀ y, σ (φ y) = ρ y)
    {N : ℕ} (hn : (RingHom.ker σ.toRingHom)^N = ⊥) (hc : u.seed.Cubic)
    (hs : ∀ y, P *ᵥ R₀ *ᵥ y = y)
    (he : Pole.Enclosed C₀ R₀ P)
    (hi : ∀ y g, Network.Flow.Mark.Group.action J g ((C₀).F (R₀ *ᵥ y)) =
      (C₀).F (R₀ *ᵥ y)) :
    ∃ E : Matrix (Fin r) ι J, ∀ j, column M u φ ((C₀).F (Pole.trigger C₀ R₀ j)) =
      embedding M u φ w *ᵥ E.col j := by
  have hc₀ (j) : ∃ c, column M u φ ((C₀).F (Pole.trigger C₀ R₀ j)) =
      embedding M u φ w *ᵥ c := by
    apply centered M u φ w σ hσ hn
    apply fixed M u φ hc (fill_inside hf _)
    obtain ⟨y,hy⟩ := Pole.trigger_mem C₀ R₀ P hs he j
    rw [hy]
    exact hi y
  choose c hc using hc₀
  exact ⟨Matrix.of fun i j => c j i,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
