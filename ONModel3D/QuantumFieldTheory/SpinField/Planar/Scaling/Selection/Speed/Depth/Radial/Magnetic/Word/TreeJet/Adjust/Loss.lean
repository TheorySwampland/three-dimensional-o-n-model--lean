module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Forecast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the thin approximation and the price of replacing every report by its calibrated thick reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Entry (Output sample)
open Signal (Mark)


open Reference (Expansion)
open Survey (Index)
variable {A ι X : Type} [Fintype A] {S : Finset Site} {m : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Channel (width m) A) (Y Z : Mark → Entry.Ring)
    (z : Fin 2 → A → ℝ) {E : ℤ → Expansion ℕ A X} {s : ℕ} {n : ℤ} (x : X)
    (g : ι → ∀ a, Output A (Z a) → ℝ)
    {w : List Mark} (hb : Baseline E s n) (l : Index w → ι)
    (hz : ∀ i : Index w, Entry.support K (Z (w.get i)) ⊆ S)
    (hy : ∀ i : Index w, Entry.support K (Y (w.get i)) ⊆ S)
    {η B D c : ℝ} {U : Index w → Set Site}
local notation "Q" => table hb S x
local notation "T" => fun i => sample K (Z (w.get i)) (hz i)
local notation "R" => fun i => sample K (Y (w.get i)) (hy i)
local notation "f" => fun a => Leaf.forecast K Y z E s n x a k r C₀ δ
local notation "f₁" => fun i => f (w.get i)
local notation "g₁" => fun i => g (l i) (w.get i)
local notation "v₁" => fun i => coeff 0 ∘ Leaf.raw K Y z E s n x (w.get i)
local notation "G" => Profile.test E s n

def cost (k : ℕ) (B D : ℝ) := 3 * ((k+1:ℝ) * (2*B) + 3*(6*D))

theorem estimate (ho : Leaf.Observed K Y z x w hb hy k r C₀ δ c B j)
    (h₀ : 0 ≤ C₀) (hD : 1 ≤ D) (hC : C₀ ≤ D) (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hB : 1 ≤ B) (hη : exp (-c*j) * B ≤ η) (hg : ∀ i o, |g₁ i o| ≤ D)
    (ht : ∀ i, ∑ o, (Q).charge (T i) o *
      |(Q).average (T i) (R i) (v₁ i) o - g₁ i o| ≤ η)
    (hs : ∀ i, Passage (Q) k r δ η (U i) (T i) (R i))
    (ha : (Q).Faithful (Kernel.independent T) k r δ η)
    (hj : Pairwise fun i j => Disjoint (U i) (U j)) :
    testNorm k r ((Survey.panel K Y z w).series G x -
      (Q).law (∏ i, output (Q) K Y Z f g k r δ (l i) (w.get i))) ≤
      η * cost k B D ^ (w.length+1) := by
  have he := (le_mul_of_one_le_right (exp_pos _).le hB).trans hη
  have he' := (exp_pos _).le.trans he
  have h := calibration K Y Z z x g hb l hz hy ho h₀ hD hC hd hη hg ht
  have hh := calibrate («f» := f) (g := g) (B := D) l hz hy v₁ h hs ha he' hd hu hj
  have hp := ho.1
  rw [← neg_sub,map_neg_eq_map] at hp
  let V := (Q).law (∏ i, report (R i) (f₁ i))
  refine (le_trans (le_of_eq (congrArg (testNorm k r) (sub_add_sub_cancel _ V _).symm))
    (map_add_le_add ..)).trans ((add_le_add hp hh).trans ?_)
  have h₁ : 0 ≤ (k+1:ℝ) * (2*B) := by have := zero_le_one.trans hB; positivity
  have h₂ : 0 ≤ 3*(6*D) := by linarith
  have h₃ := pow_le_pow_left₀ h₁ (le_add_of_nonneg_right h₂) (w.length+1)
  have h₄ := pow_le_pow_left₀ h₂ (le_add_of_nonneg_left h₁) (w.length+1)
  refine (add_le_add (mul_le_mul he h₃ (pow_nonneg h₁ _) he')
    (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*η))).trans ?_
  rw [cost,mul_pow (3:ℝ)]
  rw [show ∀ t : ℝ, η*t + 2*η*t = η*(3*t) from fun t => by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)) (pow_nonneg (add_nonneg h₁ h₂) _)) he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
