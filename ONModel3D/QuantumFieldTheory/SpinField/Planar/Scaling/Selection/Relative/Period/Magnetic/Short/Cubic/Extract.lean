module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Channels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Coeff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Combine external readings and the return equation over a finite jet algebra. -/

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

open Network.Flow (Fit Family Wide Tuning)
open Network.Flow.Mark (Space Exterior panel gram Chain Trace Book Linked observe)
open Network.Flow.Slot (Room Placement Local)
open Network.Flow.Joint.Change (array realArray power solution kernelMatrix weightedPanel localColumn)
open Network.Flow.Mark.Group (coeff coeff_fixed action)
open Letter.Period (Neutral)
open Letter.Period.Magnetic.Germ (sample)
open Recovery.Letter.Restart.Symmetry (Group3)
open Free (Fields)
open scoped Matrix

variable {κ ι τ : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] [Fintype τ]

variable {a} {α : ℝ} (u : Fields a α) (w : Neutral s)
    {J : Type} [CommRing J] [Algebra ℝ J] [FiniteDimensional ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
    {F : Network.Flow.Frame κ} {D : Module.End J (κ → J)}
    (hD : ∀ y, gram F (u.read M φ) (D y) = y)
    (P : Matrix τ κ J) (R₀ : Matrix κ τ J) (Z₀ : Matrix (Fin r) τ J)
    {l : ℕ} (hf : Fit F) (hl : 0 < l) (hd : F.ratio.val^l = (width m:ℝ)^F.long)

local notation "C₀" => panel F (u.read M φ) D hD
local notation "I₃" => EnergyIndex v 3 3
local notation "W₀" => basis M u φ P Z₀ w F

include hf hl hd in
set_option maxHeartbeats 1300000 in
theorem extract (σ : J →ₐ[ℝ] ℝ) (hσ : ∀ y, σ (φ y) = ρ y)
    (hc : u.seed.Cubic) (hs : ∀ y, P *ᵥ R₀ *ᵥ y = y)
    (he : Pole.Enclosed C₀ R₀ P)
    (hi : ∀ y g, action J g ((C₀).F (R₀ *ᵥ y)) = (C₀).F (R₀ *ᵥ y))
    {c : Book κ} {X : Matrix τ (Fin r) J} {A₀ : Matrix (Fin r) (Fin r) J}
    {Y : Family → Fin r → J} (ht : Tested (u.read M φ) hD c σ l P R₀ Z₀ X A₀ Y) :
    IsUnit W₀ ∧ (∃ T, A₀ * T = 1 ∧ T^l * W₀ = W₀ * motion M φ w ^ F.long) ∧
    ∀ (O : Family), Book.Remote F O → ∀ (V₀ : Space J →ₗ[J] J) (t : I₃ → J),
      c.Socket (u.read M φ) D (F := F) O V₀ → Paired M u φ V₀ t →
      ∀ y : Fin r → J, Y O ⬝ᵥ (W₀ *ᵥ y) = t ⬝ᵥ (embedding M u φ w *ᵥ y) := by
  obtain ⟨⟨T,hT⟩,hv⟩ := ht
  obtain ⟨hw,hT₀,ho⟩ := attached M u φ hD P R₀ Z₀ hf hl
    (Nat.pos_of_ne_zero F.long_pos) hd w σ hσ hc hs he hi hT
  refine ⟨hw,⟨T,hT.inverse,hT₀⟩,?_⟩
  intro O hO V₀ t hv₀ hq y
  obtain ⟨hu,hv₁⟩ := hv O hO V₀ hv₀
  exact (ho V₀ t hq _ hu hv₁ y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
