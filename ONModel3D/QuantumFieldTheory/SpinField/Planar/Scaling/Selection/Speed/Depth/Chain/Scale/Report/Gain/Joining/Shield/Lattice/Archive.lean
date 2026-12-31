module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Register
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The stem records all cells down to a fixed fraction of the
ball radius. A descent retains every sufficiently coarse cell, so
only one bounded range of sizes requires a new packing estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Shield.Tree (Grid Balls Density eligible shrink)
open March (Zone Prior Spacing)
open Frontier (Layout)
open scoped Classical

variable {T : Type} {R : ℝ} {k : ℕ} {i j : T}

open Ledger (Stamp extra)

variable {U : Type} [DecidableEq U]

structure Archive (U : Type) where
  center : U → Space
  side : U → ℝ
  positive : ∀ u, 0 < side u
  distinct : ∀ i j t, t ≤ side i → t ≤ side j → dist (center i) (center j) ≤ t/2 →
    |side i-side j| ≤ t/2 → i = j

namespace Archive

variable (A : Archive U) {p a b r t : ℝ} {z y : Space}

def fee (p a : ℝ) : ℕ := ⌈(2*(1 + (60+a)/(p/4)))^4⌉₊

omit [DecidableEq U] in
theorem bound (hp : 0 < p) (ha : 256 ≤ a)
    (hr : 0 < r) (S : Finset U) (he : ∀ u ∈ S, p*r ≤ A.side u ∧
      A.side u ≤ a*r ∧ dist z (A.center u) ≤ 60*r + A.side u) :
    S.card ≤ fee p a := by
  have ha' : 0 < a := by linarith only [ha]
  have hu : 0 < p/4*r := by positivity
  have hR : 0 ≤ (60+a)*r := by positivity
  have hb := packing S (fun u => place (A.center u) (A.side u)) (z := place z 0) hR hu
  have hc : (60+a)*r/(p/4*r) = (60+a)/(p/4) := mul_div_mul_right _ _ hr.ne'
  rw [hc] at hb
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans (hb ?_ ?_) (Nat.le_ceil _)
  · intro u h
    obtain ⟨_,hv,hd⟩ := he u h
    apply (near hR).mpr
    rw [zero_sub,abs_neg,abs_of_pos (A.positive _)]
    constructor <;> linarith only [hv,hd,hr]
  intro i hi j hj hd
  rw [show 2*(p/4*r) = p*r/2 by ring] at hd
  obtain ⟨hx,hy⟩ := (near (by positivity)).mp hd
  exact A.distinct i j _ (he i hi).1 (he j hj).1 hx hy

variable [Fintype U]

def stem (p b : ℝ) (z : Space) (r : ℝ) : Finset U :=
  univ.filter fun u => p*r ≤ A.side u ∧ A.side u ≤ b ∧
    dist z (A.center u) ≤ 60*r + A.side u

omit [DecidableEq U] in
theorem mem_stem {u : U} : u ∈ A.stem p b z r ↔
    p*r ≤ A.side u ∧ A.side u ≤ b ∧ dist z (A.center u) ≤ 60*r + A.side u := by
  simp [stem]

omit [DecidableEq U] in
theorem shallow (hp : 0 < p) (ha : 256 ≤ a)
    (hr : 0 < r) (hb : b ≤ a*r) : (A.stem p b z r).card ≤ fee p a := by
  refine A.bound (z := z) hp ha hr _ ?_
  intro i hi
  obtain ⟨hl,hu,hd⟩ := (A.mem_stem).mp hi
  exact ⟨hl,hu.trans hb,hd⟩

theorem descend (hp : 0 < p) (hp' : p ≤ 1) (ha : 256 ≤ a)
    (ht : 0 < t) (htr : 3*t ≤ 2*r) (hrt : r ≤ a*t) (hy : dist z y ≤ 15*r) :
    extra (A.stem p b y t) (A.stem p b z r) ≤ fee p a := by
  refine A.bound (z := y) hp ha ht _ ?_
  intro i hi
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  obtain ⟨hl,hu,hd⟩ := A.mem_stem.mp h
  refine ⟨hl,?_,hd⟩
  have hs : A.side i < p*r := lt_of_not_ge fun he => h' (A.mem_stem.mpr ⟨he,hu,by
    linarith only [hd,htr,ht,hy,dist_triangle z y (A.center i)]⟩)
  exact hs.le.trans ((mul_le_of_le_one_left (by linarith only [ht,htr]) hp').trans hrt)

def stamp (hp : 0 < p) (hp' : p ≤ 1) (ha : 256 ≤ a) (b : ℝ) : Stamp Space U where
  stem := A.stem p b
  fee := fee p a
  ratio := a
  large := ha
  horizon := b
  shallow _ _ hr hb := A.shallow hp ha hr hb
  descend _ _ _ _ ht htr hrt hy := A.descend hp hp' ha ht htr hrt hy

end Archive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
