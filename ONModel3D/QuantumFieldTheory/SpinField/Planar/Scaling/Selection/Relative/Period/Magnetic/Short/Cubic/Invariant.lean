module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Neutral
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Range
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Level
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The fixed cubic output lifts to a centered packet over the full stationary residue extension. -/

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

open Letter.Period (Neutral)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped RealInnerProductSpace
variable (w : Neutral s)

def average : Matrix I₃ I₃ J :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, rotate M u φ g

theorem commutes (g : Group3) :
    rotate M u φ g * embedding M u φ w = embedding M u φ w := by
  ext i k
  simp only [Matrix.mul_apply,rotate,Spin.rotate,embedding,Matrix.of_apply,Matrix.map_apply,
    ← map_mul,← map_sum]
  rw [← Smooth.turn_entry a M g u.spectrum le_rfl,Smooth.turn_centered]

private theorem avg {E : Type} [AddCommGroup E] [Module ℝ E] (x : E) :
    (Fintype.card Group3:ℝ)⁻¹ • ∑ _g : Group3, x = x := by
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

theorem average_keeps : average M u φ * embedding M u φ w = embedding M u φ w := by
  rw [average,Matrix.smul_mul,Matrix.sum_mul]
  simp only [commutes]
  exact avg _

theorem average_fixes {x : I₃ → J} (hx : ∀ g, rotate M u φ g *ᵥ x = x) :
    average M u φ *ᵥ x = x := by
  rw [average,Matrix.smul_mulVec,Matrix.sum_mulVec]
  simp only [hx]
  exact avg _

variable (σ : J →ₐ[ℝ] ℝ) (hσ : ∀ y, σ (φ y) = residue a.drift M a.experiment.zero y)

include hσ in
theorem coefficients (j : I₃) :
    ∃ c : Fin r → ℝ, ∀ i, σ (average M u φ i j) = ∑ k, c k * σ (embedding M u φ w i k) := by
  let V := u.spectrum
  let he := V.outside.low le_rfl
  let p₀ := Smooth.toLowRows he V 3
  obtain ⟨c,hc⟩ := Smooth.average_real (s := s) (he := he) (term 0 ((V.layer 3).column j))
  refine ⟨c,fun i => ?_⟩
  let i₀ : Selection.Return.Local.EnergyIndex v 3 := i
  have hi := hc i₀
  rw [v.U.reynolds_apply,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply] at hi
  simp only [average,Matrix.smul_apply,Matrix.sum_apply,map_smul,map_sum,rotate,Spin.rotate,
    Matrix.map_apply,Matrix.of_apply,hσ,Smooth.turnMatrix,Band.Spectrum.entry,Pair.residue_eval,
    embedding_base M u φ w σ hσ]
  have h₀ (g : Group3) :
      constantCoeff ((V.dual 3).row i (Smooth.turn v r g ((V.layer 3).column j))) =
        Selection.Return.Local.energyReadings he
          (v.U.onTest v.fixed g (term 0 ((V.layer 3).column j))) i := by
    have ht := p₀.base i (Smooth.turn v r g ((V.layer 3).column j))
    rw [Smooth.turn,term_linear] at ht
    exact ht
  rw [sum_congr rfl (fun g _ => h₀ g)]
  exact hi

include hσ in
theorem centered {N : ℕ} (hn : (RingHom.ker σ.toRingHom)^N = ⊥)
    {x : I₃ → J} (hx : ∀ g, rotate M u φ g *ᵥ x = x) :
    ∃ c, x = embedding M u φ w *ᵥ c :=
  Spin.fixed_span σ hn (average_keeps M u φ w) (coefficients M u φ w σ hσ)
    (average_fixes M u φ hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
