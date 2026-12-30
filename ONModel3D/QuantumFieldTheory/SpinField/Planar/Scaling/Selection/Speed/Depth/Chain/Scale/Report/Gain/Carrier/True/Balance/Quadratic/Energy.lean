module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Cutoff
import Mathlib.Tactic.Positivity

/-! Control the finite energy after bounding the layer values and
truncating their radii. Translation costs no moment factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Taylor (table logChange)
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {P : Precision} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {i j n k r N : ℕ} {V : Finset Site} {d D : ℝ}

open Feedback (summed)
open Tier (Slim lo)
open Filter
open scoped Topology
variable {f g : ∀ r, Word A r → ℝ} {X Y Z : Hilbert p}

open Critical.Cut (box_subset)
variable {s m I : ℕ}

structure Within (P : Precision) (n : ℕ) : Prop where
  length : ((n+1:ℕ):ℝ) ≤ P.H
  volume : ((box n).card:ℝ) ≤ P.H

theorem Within.lower (h : Within P n) (hm : m ≤ n) : Within P m :=
  ⟨(Nat.cast_le.mpr (Nat.succ_le_succ hm)).trans h.length,
    (Nat.cast_le.mpr (card_le_card (box_subset hm))).trans h.volume⟩

theorem Within.layers (h : Within P n) :
    ((univ : Finset ↥(range (n/16+1))).card:ℝ) ≤ P.H := by
  rw [card_univ,Fintype.card_coe,card_range]
  exact (h.lower (Nat.div_le_self _ _)).length

theorem Within.sites (h : Within P n) :
    ((univ : Finset ↥(box (3*n/4))).card:ℝ) ≤ P.H := by
  rw [card_univ,Fintype.card_coe]
  exact (h.lower (by omega : 3*n/4 ≤ n)).volume

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem stub_bound (P : Precision) (f : ∀ r, Word A r → ℝ) (s r : ℕ) (x : Word A r) :
    |stub P f s r x| ≤ P.H^2 := by
  unfold stub
  split
  · exact Spin.cut_bound (P.pow_pos _).le _
  rw [abs_zero]
  exact (P.pow_pos _).le

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem energy_bound (hn : Within P n) (f : ∀ r, Word A r → ℝ) (s : ℕ) (x : Word A n) :
    |energy (stub P f s) n x| ≤ P.H^4 := by
  unfold energy
  refine P.sum_bound _ hn.layers (n := 3) fun j _ => ?_
  exact P.sum_bound _ hn.sites (n := 2) fun u _ => stub_bound ..

theorem energy_error (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
    (hk : 0 < k) (hd : 0 < d) (hD : D ≤ P.H) (hf : Decays p ((P.reserve+1)*k) d D f)
    (he : exp (-(d*s)) ≤ P.E) (hn : Within P n) :
    Moment (table p hp (box n)) k (P.err 3)
      (fun x => energy f n x - energy (stub P f s) n x) := by
  let R := ↥(range (n/16+1))
  let V := ↥(box (3*n/4))
  let t (j : R) (u : V) := energy_support (n := n)
    (Nat.lt_succ_iff.mp (mem_range.mp j.property)) u.property
  let g (j : R) (u : V) (x : Word A n) :=
    f j.val (energy_word (t j u) x) - stub P f s j.val (energy_word (t j u) x)
  have hx (j : R) (u : V) : Moment (table p hp (box n)) k (P.err 1) (g j u) :=
    ((table_crop hp hh (t j u)).moment (fun y => f j.val y - stub P f s j.val y)).mpr (stub_moment hp hk hd hD hf he j.val)
  have hu (j : R) := Moment.total univ hk hn.sites (F := g j) (fun u _ => hx j u)
  have ha := Moment.total univ hk hn.layers (F := fun j x => ∑ u : V, g j u x) (fun j _ => hu j)
  simpa only [g,t,energy,sum_sub_distrib] using! ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
