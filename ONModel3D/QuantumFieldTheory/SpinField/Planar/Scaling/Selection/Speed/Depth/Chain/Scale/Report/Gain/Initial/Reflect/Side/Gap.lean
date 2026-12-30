module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The two support margins and their meaning for a pair on a physical side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (cellValue)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

/-- A single reading and its strictly larger comparison wall. -/
structure Margin (v : Parameters) (r s : ℕ) : Prop where
  inner : r < s
  ratio : (r:ℝ)+1 ≤ v.d^v.c*s
  small : (s:ℝ) ≤ v.d^(-v.g)

/-- The geometric restrictions for transporting a pair to the fine table. -/
structure Leap (v : Parameters) (M l r : ℕ) : Prop where
  large : v.d^(-(1/5000:ℝ)) ≤ width M
  short : 256*((l:ℝ)+1) ≤ v.d^(-v.g)
  positive : 0 < l
  ring : ((width M*(8*l):ℕ):ℝ) ≤ v.d^(1/100:ℝ)*r
  inner : r ≤ v.n

variable {v : Parameters} {l M r u s : ℕ}

theorem Leap.room (h : Leap v M l r) : width M*(8*l) ≤ r :=
  Nat.cast_le.mp (h.ring.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (Real.rpow_le_one v.rates.pos.le v.rates.small (by norm_num))))

theorem Leap.below (h : Leap v M l r) : width M ≤ v.n :=
  (Nat.le_mul_of_pos_right _ (show 0 < 8*l from Nat.mul_pos (by decide) h.positive)).trans
    (h.room.trans h.inner)

theorem Leap.fits (h : Leap v M l r) (hm : Margin v u s) : s ≤ width M := by
  have h₀ : v.g ≤ 1/5000 := by linarith only [v.rates.gap,v.rates.upper]
  exact Nat.cast_le.mp (hm.small.trans ((v.rates.weaker (neg_le_neg h₀)).trans h.large))

theorem Leap.gap (h : Leap v M l r) : (width M:ℝ)*(8*l) ≤ v.d^v.c*r := by
  have ht := h.ring.trans (mul_le_mul_of_nonneg_right
    (v.rates.weaker v.rates.narrow) (Nat.cast_nonneg _))
  push_cast at ht
  exact ht

variable {A : Type} {f g : (Site → A) → ℝ}

/-- The present alarm is a subevent of the old one, which had a
smaller support and whose wall price is already known. -/
structure Earlier (v : Parameters) (l s : ℕ) (f g : (Site → A) → ℝ) : Prop where
  current : ∃ r < l, Reads (box r) f
  previous : ∃ u, Margin v u s ∧ Reads (box u) g
  dominate : ∀ w, f w ≤ g w
  room : 64*(s+1) ≤ l

theorem Earlier.read (h : Earlier v l s f g) : Reads (box (4*l)) (paired l f) := by
  obtain ⟨r,hr,hf⟩ := h.current
  refine (hf.mul (hf.shift (pole l))).extend
    (Finset.union_subset (Cut.box_subset (by omega)) (inside_move ?_))
  rw [pole_norm]
  push_cast
  linarith only [(Nat.cast_lt.mpr hr : (r:ℝ) < l),Nat.cast_nonneg (α := ℝ) l]

theorem Earlier.distance (h : Earlier v l s f g) :
    4*((s:ℝ)+s) < dist 0 (pole l) := by
  rw [dist_zero_left,pole_norm]
  have h₀ : 64*((s:ℝ)+1) ≤ l := by exact_mod_cast h.room
  linarith only [h₀,Nat.cast_nonneg (α := ℝ) s]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

theorem Earlier.endpoints {ℓ : ℕ} {P : Sensor A 0 ℓ} {U : ℝ}
    (h : Earlier v l s f g) (hP : Repeated ℓ P.read) (hpaid : physical P s g ≤ U) :
    Endpoints P l s U (paired l f) := by
  obtain ⟨r,hr,hf⟩ := h.current
  obtain ⟨u,hu,hg⟩ := h.previous
  exact Readout.endpoints hP hf hg h.dominate hr hu.inner h.room hpaid

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
