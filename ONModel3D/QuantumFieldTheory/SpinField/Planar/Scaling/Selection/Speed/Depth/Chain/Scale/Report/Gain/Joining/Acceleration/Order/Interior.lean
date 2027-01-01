module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An entire packet contributing to the smaller window is
contained in the larger one, without any size cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Register (Geometry)
variable {m N i j : ℕ} {H r u δ : ℝ} {x y : Site}

local notation "b" => (width m : ℝ)


variable (g : Geometry m H r u δ)
include g

theorem contains (hj : j < N/2) {D : Finset (Finset Site)} (h : Register.Packet H D) (v : Turn.Draw.Mark D)
    (hy : ∀ y ∈ Turn.Draw.output m v, y ∈ cone m N i (j+1)) :
    ∀ X ∈ D, ∀ x ∈ X, x ∈ cone m N (i+1) j := by
  intro X hX x hx
  obtain ⟨y,ht,hd⟩ := Turn.Draw.covered v hX (h.connected X hX) g.positive.le m hx
  have hw : b = 2*m+1 := by simp [width]
  have hb : (m:ℝ)+54*H ≤ 2*b := by linarith only [hw,g.wide,Nat.cast_nonneg (α := ℝ) m]
  exact (cross hj (hd.trans hb)).2 (hy y (mem_biUnion.mpr ⟨X,hX,ht⟩))

theorem central {n : ℕ} (hn : 8*n ≤ N) (hx : x ∈ Translation.window n) :
    x ∈ cone m N 0 0 := by
  have hb : 2 ≤ b := by linarith only [g.broad]
  have ht := Critical.mem_box_norm.mp hx
  rw [Translation.radius,Nat.cast_pow,Nat.cast_ofNat] at ht
  simp only [cone,Set.mem_ofPred_eq,Nat.cast_zero,zero_add,pow_zero,one_mul,mul_one]
  have hp := ht.trans ((pow_le_pow_left₀ (by norm_num) hb n).trans
    (pow_le_pow_right₀ (one_le_two.trans hb) (show n ≤ N/2 by omega)))
  exact hp.trans (le_mul_of_one_le_left (by positivity) one_le_two)

theorem within :
    ∀ᶠ N : ℕ in atTop, ∀ i ≤ 3*(N/4), ∀ x ∈ cone m N i 0, ‖x‖ ≤ b^N/8 := by
  have hb : 2 ≤ b := by linarith only [g.broad]
  filter_upwards [interior hb zero_le_two] with N hN i hi x hx
  have hz : (0:Site) ∈ Translation.window 0 := Critical.mem_box_norm.mpr
    (by rw [norm_zero]; exact Nat.cast_nonneg _)
  refine hN 0 (by omega) 0 hz (N/2) le_rfl i hi x ?_
  simpa only [cone,Set.mem_ofPred_eq,pow_zero,one_mul,sub_zero] using hx


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
