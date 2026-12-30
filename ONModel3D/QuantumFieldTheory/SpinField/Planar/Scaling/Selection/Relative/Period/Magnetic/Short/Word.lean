module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Leading
import Mathlib.Tactic.Ring

/-! Ordinary magnetic words in the stationary quotient. Every point
carries its own unit, and scaling multiplies the reading by the
same power of the one-leg factor at each input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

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
open Network.Flow (Family Plain Item join leaf)
open Network.Flow.Slot (shrinkBy)
open Critical (Spacing)

def radix (m : ℕ) : Spacing := ⟨width m,Nat.cast_pos.mpr (width_pos m)⟩

def locations (w : Family) : Cloud w.1 := fun i => (w.2 i).center

def tags (W : Fin 2 → Label s) (w : Family) (i : Fin w.1) := W (w.2 i).pin.2.2

def units {J : Type} [CommMonoid J] (χ : ℝ → J) (w : Family) := ∏ i, χ (w.2 i).first

variable (W : Fin 2 → Label s) (χ : ℝ → QuotientRing (Fin r) a.drift M)

def moment (w : Family) := units χ w * kernel a M (tags W w) (region (locations w))

theorem moment_join (u w : Family) :
    moment a M W χ (join u w) =
      units χ u * units χ w * direct a M (tags W u) (tags W w) (locations u) (locations w) := by
  have he : locations (join u w) = Fin.append (locations u) (locations w) := by
    funext i
    cases i using Fin.addCases
    · simp only [locations,Network.Flow.join,Fin.append_left]
    · simp only [locations,Network.Flow.join,Fin.append_right]
  have hg : tags W (join u w) = Fin.append (tags W u) (tags W w) := by
    funext i
    cases i using Fin.addCases
    · simp only [tags,Network.Flow.join,Fin.append_left]
    · simp only [tags,Network.Flow.join,Fin.append_right]
  have hu : units χ (join u w) = units χ u * units χ w := by
    change (∏ i : Fin (u.1+w.1), χ (Fin.append u.2 w.2 i).first) = _
    rw [Fin.prod_univ_add]
    simp only [units,Fin.append_left,Fin.append_right]
  rw [moment,he,hg,hu]
  rfl

theorem moment_central (hχ : χ 1 = 1) (O : Family) (j : Fin 2) :
    moment a M W χ (join O (leaf (Network.Flow.Frame.unit,j))) =
      units χ O * kernel a M (Fin.cons (W j) (tags W O) : Fin (O.1+1) → Label s)
        (region (origin (locations O))) := by
  rw [moment_join,direct_comm]
  have he : units χ (leaf (Network.Flow.Frame.unit,j)) = 1 := by
    change (∏ _ : Fin 1, χ 1) = 1
    simp [hχ]
  rw [he,mul_one]
  exact congrArg (_ * ·) (central a M (W j) (tags W O) (locations O))

theorem tags_smaller (w : Family) (n : ℕ) :
    tags W (shrinkBy (lens (radix m) n) w) = tags W w := by
  funext i
  change W (Item.scale _ (w.2 i)).pin.2.2 = W (w.2 i).pin.2.2
  cases w.2 i <;> rfl

theorem locations_smaller (m : ℕ) (w : Family) (n : ℕ) :
    locations (shrinkBy (lens (radix m) n) w) = smaller m n (locations w) :=
  funext fun i => Item.center_scale _ (w.2 i)

theorem units_smaller {t : B} (hχ : ∀ n : ℕ, ∀ x > (0:ℝ), χ ((b⁻¹)^n*x) = t^n * χ x)
    (w : Family) (n : ℕ) :
    units χ (shrinkBy (lens (radix m) n) w) = (t^w.1)^n * units χ w := by
  have he (i) : χ (Item.scale (lens (radix m) n) (w.2 i)).first = t^n * χ (w.2 i).first := by
    rw [Item.first_scale]
    exact hχ _ _ (w.2 i).first_pos
  change (∏ i : Fin w.1, χ (Item.scale (lens (radix m) n) (w.2 i)).first) = _
  simp only [units,he,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,pow_right_comm t n w.1]

theorem moment_smaller {t : B} (hχ : ∀ n : ℕ, ∀ x > (0:ℝ), χ ((b⁻¹)^n*x) = t^n * χ x)
    (w O : Family) (n : ℕ) :
    moment a M W χ (join O (shrinkBy (lens (radix m) n) w)) =
      units χ O * units χ w * ((t^w.1)^n *
        direct a M (tags W w) (tags W O) (smaller m n (locations w)) (locations O)) := by
  rw [moment_join,direct_comm,tags_smaller,locations_smaller,units_smaller a M χ hχ]
  rw [mul_comm ((t^w.1)^n) (units χ w),← mul_assoc (units χ O),mul_assoc (units χ O * units χ w)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
