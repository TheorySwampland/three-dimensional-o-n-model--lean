module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Shell.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Block.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lower bound on the field near just one endpoint suffices for
uniform transverse decay between the two report cubes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Dose (arm)
open Sphere.Barrier.Shell (Stock loss grow)
open Equator.Window.Bridge (in_cube)
open Block (Suppressed)

variable {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : ↥Λ → ℝ}
    {K k δ p : ℝ} {s t u W R n : ℕ} {c d : Site}

theorem subcube (hd : d ∈ move c (box s)) (h : s+t ≤ u) :
    move d (box t) ⊆ move c (box u) := by
  intro x hx
  rw [in_cube] at hd hx ⊢
  exact (dist_triangle _ d _).trans ((add_le_add hx hd).trans
    (by exact_mod_cast (show t+s ≤ u by omega)))

theorem suppressed (hR : 1 ≤ R) (hW : 8 ≤ W) (hs : 4*R+1 ≤ W) (hk : 1 < k)
    (hδ : 0 ≤ δ) (hf : 0 ≤ f) (hp : 0 ≤ p) (he : loss k ^ n ≤ p^2)
    (hc : move c (box (2*(1024^n*W))) ⊆ Λ) (hd : move d (box (40*R)) ⊆ Λ)
    (hg : 4*((1024^n*W:ℕ):ℝ) ≤ dist c d)
    (h : ∀ x ∈ move c (box (4*R)), Stock ν K k δ (move (-x) Λ) W n)
    (hb : ∀ i : ↥Λ, i.val ∈ move c (box (2*(1024^n*W))) → δ ≤ f i) :
    Suppressed f R c d p := by
  intro i j hi hj
  have hv := grow W n
  have hdist : ((1024^n*W:ℕ):ℝ) + ((2*R:ℕ)+1) < dist i.val j.val := by
    have hi' := in_cube.mp hi
    have hj' := in_cube.mp hj
    rw [dist_comm] at hi'
    have hu : 4*(R:ℝ)+1 ≤ ((1024^n*W:ℕ):ℝ) := by exact_mod_cast hs.trans hv
    have h₁ : dist c d ≤ dist c i.val + dist i.val j.val + dist j.val d :=
      (dist_triangle c j.val d).trans (add_le_add (dist_triangle c i.val j.val) le_rfl)
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hi' hj'
    rw [Nat.cast_mul (2:ℕ),Nat.cast_ofNat]
    linarith only [hu,hg,hi',hj',h₁,Nat.cast_nonneg (α := ℝ) R]
  have h₀ := rapid_at i j hW hk hδ (h _ hi) hf
    (fun a ha => hb a (subcube hi (by omega) (Finset.mem_sdiff.mp ha).1))
    (s := 2*R) (by omega) ((subcube hi (by omega)).trans hc)
    ((subcube hj (by omega)).trans hd) hdist
  apply le_of_sq_le_sq _ (by positivity)
  exact h₀.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
