module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Cost
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cubical grid in the sup norm. The extra coordinate used to
count tasks is their radius. The number of grid points does not
depend on the terminal generation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Shield.Tree (Grid Balls Density eligible shrink)
open scoped Classical

abbrev Space := Fin 3 → ℝ

variable {T : Type} {n : ℕ} {x z : Fin n → ℝ} {R r : ℝ}

def length (R r : ℝ) := ⌊2*R/r⌋₊ + 1

def cell (z : Fin n → ℝ) (R r : ℝ) (i : Fin n → Fin (length R r)) :
    Fin n → ℝ := fun j => z j - R + (i j).val * r

def net (z : Fin n → ℝ) (R r : ℝ) : Finset (Fin n → ℝ) :=
  univ.image (cell z R r)

theorem close (hx : dist z x ≤ R) (hr : 0 < r) : ∃ y ∈ net z R r, dist y x ≤ r := by
  have hd (j : Fin n) : 0 ≤ x j - z j + R ∧ x j - z j + R ≤ 2*R := by
    have he := (dist_le_pi_dist z x j).trans hx
    rw [Real.dist_eq,abs_le] at he
    constructor <;> linarith only [he]
  let i : Fin n → Fin (length R r) := fun j =>
    ⟨⌊(x j - z j + R)/r⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hd j).2 hr.le))⟩
  refine ⟨cell z R r i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,(dist_pi_le_iff hr.le).mpr ?_⟩
  intro j
  have hu : ((i j).val:ℝ) * r ≤ x j - z j + R :=
    (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (hd j).1 hr.le))
  have hl : x j - z j + R < ((i j).val + (1:ℝ)) * r :=
    (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  rw [Real.dist_eq,abs_le,cell]
  constructor <;> linarith only [hu,hl,hr]

theorem count (hR : 0 ≤ R) (hr : 0 < r) (z : Fin n → ℝ) :
    ((net z R r).card:ℝ) ≤ (2*(1+R/r))^n := by
  have hu : (length R r : ℝ) ≤ 2*(1+R/r) := by
    unfold length
    rw [Nat.cast_add,Nat.cast_one]
    have ht := Nat.floor_le (show 0 ≤ 2*R/r by positivity)
    rw [mul_div_assoc] at ht
    rw [mul_div_assoc]
    linarith only [ht]
  refine (Nat.cast_le.mpr (card_image_le (s := univ) (f := cell z R r))).trans ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hu _

def grid : Grid Space where
  net := net
  constant := 8
  positive := by norm_num
  close := close
  count z _ _ hR hr := (count hR hr z).trans_eq (by ring)

theorem packing (S : Finset T) (f : T → Fin n → ℝ) (hR : 0 ≤ R) (hr : 0 < r)
    (hx : ∀ i ∈ S, dist z (f i) ≤ R)
    (hd : ∀ i ∈ S, ∀ j ∈ S, dist (f i) (f j) ≤ 2*r → i = j) :
    (S.card:ℝ) ≤ (2*(1+R/r))^n := by
  choose y hy using fun i : ↥S => close (hx i i.property) hr
  let g : ↥S → ↥(net z R r) := fun i => ⟨y i,(hy i).1⟩
  have hg : Function.Injective g := by
    intro i j he
    have he' : y i = y j := congrArg Subtype.val he
    refine Subtype.ext (hd i i.property j j.property ?_)
    have h := (hy i).2
    rw [he',dist_comm] at h
    exact (dist_triangle _ (y j) _).trans ((add_le_add h (hy j).2).trans_eq (two_mul _).symm)
  have hu := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe,Fintype.card_coe] at hu
  exact (Nat.cast_le.mpr hu).trans (count hR hr z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
