module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A calibrated inner pair passes to any common exterior record, with an explicit first absolute moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay

open Critical Filter Finset Real TreeJet WordJet PowerSeries
open Exchange.Projection (Bounds)
open Wedge (Matches tolerance)
open scoped Classical Topology

variable {A I J O P₀ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype O] [Fintype P₀]
    {S : Finset Site} {U : Set Site} {k : ℕ} {δ : ℝ} {q : Bounds k}
    {Q : Model (↥S → A)} {Y : Kernel (↥S → A) I} {T : Kernel (↥S → A) J}
    {P : Kernel (↥S → A) O} {V : Kernel (↥S → A) P₀}
    {u v : I → Direction} {f : O → Direction} {g : P₀ → Direction}
local notation "a₀" => Q.predict T Y k q.s δ u
local notation "b₀" => Q.predict T Y k q.s δ v
local notation "M" => q.M
local notation "B" => q.B
local notation "E" => q.E

def fee (k : ℕ) (b : ℝ) := 2*((k:ℝ)+1)*(2*(506*b^5)+16)

set_option maxHeartbeats 1200000 in
theorem fare (ht : Q.Faithful T k q.s (tolerance k) q.τ)
    (hj : Q.Faithful (Y.join T) k q.s (tolerance k) q.τ)
    (ha : Q.Accurate T Y (Expense.empty (↥S → A)) k q.s δ q.τ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hp : ∀ i, 0 < Q.charge T i)
    (hf : ∀ i, testNorm k q.s (u i) ≤ B) (hg : ∀ i, testNorm k q.s (v i) ≤ B)
    (he : Q.fare Y k q.s (u-v) ≤ 506*B^5*E) :
    Q.fare T k q.s (a₀-b₀) ≤ fee k B * E := by
  have hB := q.height
  have h₁ (i) : testNorm k q.s ((u-v) i) ≤ 2*B := by
    rw [Pi.sub_apply,two_mul]
    exact (map_sub_le_add ..).trans (add_le_add (hf i) (hg i))
  have h₂ : Matches Q T k q.s b₀ (source Q Y u T)
      ((1+tolerance k)*Q.fare Y k q.s (u-v)+q.τ*(2*B)+q.τ*B) := by
    intro a hx
    have hh := (map_add_le_add ..).trans (add_le_add
      (joint_change hj (Wedge.tolerance_pos _).le (by positivity) h₁ hx)
      (project ha hB hg a hx))
    rwa [sub_add_sub_cancel] at hh
  have hx (i) : testNorm k q.s ((a₀) i) ≤ 3*B :=
    Q.predict_bound T Y hd hu u hf i (hp i)
  have hy (i) : testNorm k q.s ((b₀) i) ≤ 3*(3*B) :=
    (Q.predict_bound T Y hd hu v hg i (hp i)).trans (by linarith only [hB])
  refine (distance (project ha hB hf) h₂ ht (by positivity) hx hy).trans ?_
  rw [fee,mul_assoc (2*_)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    (show 1+tolerance k ≤ 2 by linarith only [tolerance_small k]) (Q.fare_nonneg Y k q.s (u-v))
  have h₄ := (mul_le_mul_of_nonneg_left q.room q.error).trans q.lower
  linarith only [he,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay
end
