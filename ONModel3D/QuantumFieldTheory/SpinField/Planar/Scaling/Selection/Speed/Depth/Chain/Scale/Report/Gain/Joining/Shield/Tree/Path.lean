module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Sum
public import Mathlib.Data.List.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coarse paths use one unrestricted starting
point and a bounded grid of choices for each subsequent center.
Retain only paths with disjoint fivefold neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

def Spaced (r : ℝ) (L : List E) := L.Pairwise (fun x y => 10*r < dist x y)

def Short (r : ℝ) (L : List E) := L.IsChain (fun x y => dist x y ≤ 15*r)

def walks (G : Grid E) (r : ℝ) : ℕ → E → Finset (List E)
  | 0, z => {[z]}
  | n+1, z => (G.net z (14*r) r).biUnion fun y => (walks G r n y).image (List.cons z)

def paths (G : Grid E) (z : E) (R r : ℝ) (n : ℕ) :=
  ((G.net z R r).biUnion (walks G r n)).filter (Spaced r)

def steps (G : Grid E) := G.constant * 15^3

variable {L : List E}

theorem walk_length (h : L ∈ walks G r n z) : L.length = n+1 := by
  induction n generalizing L z with
  | zero =>
    rw [walks,mem_singleton] at h
    rw [h]
    rfl
  | succ n ih =>
    rw [walks] at h
    obtain ⟨_,_,hx⟩ := mem_biUnion.mp h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    rw [List.length_cons,ih hl]

theorem path_length (h : L ∈ paths G z R r n) : L.length = n+1 := by
  obtain ⟨_,_,hl⟩ := mem_biUnion.mp (mem_filter.mp h).1
  exact walk_length hl

theorem step_pos (G : Grid E) : 0 < steps G :=
  mul_pos G.positive (by norm_num)

private theorem count {U V : Type} [DecidableEq V] (X : Finset U) (S : U → Finset V)
    (h : ∀ i ∈ X, ((S i).card:ℝ) ≤ d) :
    ((X.biUnion S).card:ℝ) ≤ X.card*d := by
  have ht := Sweep.list_cost (p := fun _ : V => 1) (fun _ => zero_le_one) X S
  simp only [sum_const, nsmul_eq_mul, mul_one] at ht
  exact ht.trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem walk_count (G : Grid E) (hr : 0 < r) (z : E) (n : ℕ) :
    ((walks G r n z).card:ℝ) ≤ (steps G)^n := by
  induction n generalizing z with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks,pow_succ']
    have h := G.count z (14*r) r (by positivity) hr
    rw [show (1:ℝ)+14*r/r = 15 by rw [mul_div_cancel_right₀ _ hr.ne']; norm_num] at h
    refine (count _ _ (d := (steps G)^n) ?_).trans
      (mul_le_mul_of_nonneg_right h (pow_nonneg (step_pos G).le _))
    exact fun y _ => (Nat.cast_le.mpr card_image_le).trans (ih y)

theorem path_count (G : Grid E) (hR : 0 ≤ R) (hr : 0 < r) (z : E) (n : ℕ) :
    ((paths G z R r n).card:ℝ) ≤ G.constant*(1+R/r)^3*(steps G)^n := by
  refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
  exact (count _ _ (fun y _ => walk_count G hr y n)).trans
    (mul_le_mul_of_nonneg_right (G.count z R r hR hr) (pow_nonneg (step_pos G).le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
