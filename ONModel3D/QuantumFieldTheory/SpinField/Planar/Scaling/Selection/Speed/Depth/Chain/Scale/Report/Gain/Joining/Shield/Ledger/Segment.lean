module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Stamp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bisect a short path of centers. The two subpaths
are charged at widths comparable with the parent, so the total
extra cost is linear in the length, including all intervening scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger

open Finset
open Shield.Tree (Balls Grid shrink family forest InBox Child Far Density Short Spaced Along)
open Sweep (Witness State)
open scoped Classical

variable {T E U : Type} [MetricSpace E] [DecidableEq U] {B : Balls T E}
    {G : Grid E} {w : Witness T} {z y : E} {r D M : ℝ} {m n : ℕ}

namespace Stamp

variable (H : Stamp E U)

def segment (f : ℕ → E) (r : ℝ) (n : ℕ) :=
  (range n).biUnion fun i => H.stem (f i) r

private theorem halves (f : ℕ → E) (r : ℝ) {p q n : ℕ} (he : p+q = n) :
    H.segment f r n ⊆ H.segment f r p ∪ H.segment (fun i => f (p+i)) r q := by
  intro u hu
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hu
  have hn := mem_range.mp hi
  by_cases h : i < p
  · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr h,hm⟩)
  refine mem_union_right _ (mem_biUnion.mpr ⟨i-p,mem_range.mpr (by omega),?_⟩)
  change u ∈ H.stem (f (p+(i-p))) r
  rwa [Nat.add_sub_of_le (not_lt.mp h)]

private theorem child (hr : 0 < r) {a n : ℕ} (ha : 0 < a)
    (hs : 3*a ≤ 2*n) (hl : n ≤ 3*a) (hz : dist z y ≤ 15*((n:ℝ)*r)) :
    extra (H.stem y (a*r)) (H.stem z (n*r)) ≤ H.fee := by
  have hs' : 3*(a:ℝ) ≤ 2*n := by exact_mod_cast hs
  have hl' : (n:ℝ) ≤ 3*a := by exact_mod_cast hl
  refine H.descend _ _ _ _ (by positivity) ?_ ?_ hz
  · linarith only [mul_le_mul_of_nonneg_right hs' hr.le]
  have hb : (n:ℝ) ≤ H.ratio*a :=
    hl'.trans (mul_le_mul_of_nonneg_right (by linarith only [H.large]) (Nat.cast_nonneg _))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb hr.le

theorem segment_bound (hr : 0 < r) (f : ℕ → E) (hn : 0 < n)
    (hf : ∀ i : ℕ, i+1 < n → dist (f i) (f (i+1)) ≤ 15*r) :
    extra (H.segment f r n) (H.stem (f 0) (n*r)) + 2*H.fee ≤ 2*H.fee*n := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      simp [segment,extra]
    let p := n/2
    let q := n-p
    have he : p+q = n := by unfold q p; omega
    have hp : 0 < p := by unfold p; omega
    have hq : 0 < q := by unfold q p; omega
    have h₁ := ih p (by omega) f hp fun i hi => hf i (by omega)
    let g := fun i => f (p+i)
    have h₂ := ih q (by omega) g hq fun i hi => hf (p+i) (by omega)
    have hx : dist (f 0) (g 0) ≤ 15*((n:ℝ)*r) := by
      change dist (f 0) (f p) ≤ _
      refine (dist_le_range_sum_dist f p).trans ?_
      calc
        _ ≤ ∑ _i ∈ range p, 15*r := sum_le_sum fun i hi => hf i (by
          have := mem_range.mp hi
          omega)
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul]
          have hpn : (p:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
          linarith only [mul_le_mul_of_nonneg_right hpn hr.le]
    have hy := H.child (z := f 0) (y := f 0) (n := n) hr hp
      (by unfold p; omega) (by unfold p; omega) (by rw [dist_self]; positivity)
    have hz := H.child (n := n) hr hq (by unfold q p; omega) (by unfold q p; omega) hx
    let A := H.stem (f 0) (n*r)
    have h₃ := (extra_triangle (H.segment f r p) _ A).trans (Nat.add_le_add_left hy _)
    have h₄ := (extra_triangle (H.segment g r q) _ A).trans (Nat.add_le_add_left hz _)
    have h₅ := (extra_mono (H.halves f r he) (Finset.Subset.refl A)).trans
      ((extra_union _ _ _).trans (Nat.add_le_add h₃ h₄))
    have h₆ : 2*H.fee*p + 2*H.fee*q = 2*H.fee*n := by rw [← Nat.mul_add,he]
    change extra (H.segment f r n) A + _ ≤ _
    omega

end Stamp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger
end
