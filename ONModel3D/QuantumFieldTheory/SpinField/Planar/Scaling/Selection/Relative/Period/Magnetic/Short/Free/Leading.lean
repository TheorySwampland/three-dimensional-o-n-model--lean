module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Functional
import Mathlib.Tactic.Ring

/-! The short cluster bound descends to the word algebra. A common
change of magnetic normalization contributes one factor per input
and removes the single output factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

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

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word

variable {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
    (W : Fin 2 → Label s) (χ : ℝ → QuotientRing (Fin r) a.drift M) (c : J)

open Network.Flow (Frame)
open Network.Flow.Slot (shrinkBy bound_mul)

theorem join_location (u w : Family) : locations (join u w) =
    Fin.append (locations u) (locations w) := by
  funext i
  cases i using Fin.addCases
  · simp only [locations,Network.Flow.join,Fin.append_left]
  · simp only [locations,Network.Flow.join,Fin.append_right]

theorem leading {γ : ℝ} {t : B} (hb : 1 < b)
    (h : Leading (moment a M W χ) (radix m) γ t) :
    Leading (Network.Flow.Mark.moment (functional a M φ W χ c)) (radix m) γ (φ t) := by
  let H := φ ∘ moment a M W χ
  refine ⟨(h.map φ).unit,fun u hu hx ho => ?_⟩
  obtain ⟨d,hd⟩ := (h.map φ).odd u hu hx ho
  refine ⟨fun k => c^(u.1-1) * d k,fun w hw hy hz => ?_⟩
  have he : Function.Injective (origin (locations w)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => hz j hj,hy⟩
  let X (n : ℕ) := join w (shrinkBy (lens (radix m) n) u)
  let Y (j : Fin 2) := join w (leaf (Frame.unit,j))
  let L := Network.Flow.Mark.moment (functional a M φ W χ c)
  let k := c^(w.1+u.1)
  have hs (j : Fin 2) : Function.Injective (locations (Y j)) := by
    rw [show Y j = _ from (rfl : Y j = join w (leaf (Frame.unit,j))),join_location]
    exact Fin.append_injective_iff.mpr ⟨hy,fun i j _ => Subsingleton.elim (α := Fin 1) i j,fun i _ => hz i⟩
  have hY (j : Fin 2) : L (Y j) = c^(w.1+1) * H (Y j) := by
    dsimp only [L]
    rw [functional_word,value,ite_eq_left (hs j)]
    rfl
  have hC : ∑ j, c^(u.1-1) * d j * L (Y j) = k * ∑ j, d j * H (Y j) := by
    have h₀ : u.1 ≠ 0 := by obtain ⟨l,hl⟩ := ho; omega
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hY,show k = c^w.1 * c^u.1 from pow_add ..,pow_succ c w.1,← pow_sub_one_mul h₀ c]
    ring
  have hX : ∀ᶠ n in atTop, L (X n) = k * H (X n) := by
    filter_upwards [apart hb (x := locations u) hx he] with n hn
    have hi : Function.Injective (locations (X n)) := by
      dsimp only [X]
      rw [join_location,locations_smaller]
      obtain ⟨hi,hj,hij⟩ := Fin.append_injective_iff.mp hn
      exact Fin.append_injective_iff.mpr ⟨hj,hi,fun i j => (hij j i).symm⟩
    dsimp only [L]
    rw [functional_word,value,ite_eq_left hi]
    rfl
  change Germ.WeakBound (fun n => γ^n •
    (L (X n) - φ t ^ n * ∑ j, c^(u.1-1) * d j * L (Y j)))
  refine weak_eventually fun μ => ?_
  obtain ⟨C,hC'⟩ := bound_mul k (hd w hw hy hz) μ
  refine ⟨C,?_⟩
  filter_upwards [hX] with n hn
  rw [hn,hC,mul_left_comm (φ t ^ n) k,← mul_sub,← mul_smul_comm]
  exact hC' n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
