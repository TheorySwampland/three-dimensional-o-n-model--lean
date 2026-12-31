module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pay successive changes from a geometric series beginning at the clipping radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail

open Set Metric Filter Real
open Refined.Surface (Sample State)
open Refined.Cell (envelope)
open Refined.Section (Bound)
open Refined.Boundary (factor multiplier)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Dyadic (step)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {F E W : Set ℂ} {κ a b s C R γ t D B y z : ℝ} {u v f : ℕ → ℝ}
    {n j k : ℕ} {p : ℂ}

local notation "P" => placed (planeNet G.net) s

def coefficient (B γ : ℝ) := B / (1-(1/2:ℝ)^γ)

theorem coefficient_pos (h : 0 < B) (hg : 0 < γ) : 0 < coefficient B γ :=
  div_pos h (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hg))

theorem release (h : 0 < a) (hg : 0 < γ) (B : ℝ) :
    coefficient B γ * a^γ - coefficient B γ * (a/2)^γ = B * a^γ := by
  have hp := sub_pos.mpr (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hg)
  rw [show a/2=(1/2)*a by ring,Real.mul_rpow (by norm_num) h.le,coefficient]
  field_simp

theorem series (ht : 0 < t) (hr : step t n ≤ R) (hg : 0 < γ) (hB : 0 < B)
    (h : ∀ i ≥ n, |f i - f (i+1)| ≤ B * R * (step t (i+1))^γ)
    (hj : n ≤ j) : |f j| + R * (coefficient B γ * (step t j)^γ) ≤
      |f n| + R * (coefficient B γ * R^γ) := by
  have hR := (Dyadic.pos ht n).trans_le hr
  induction j, hj using Nat.le_induction with
  | base =>
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Dyadic.pos ht n).le hr hg.le)
        (coefficient_pos hB hg).le) hR.le)
  | succ i hi ih =>
    have hy := h i hi
    have hs := release (Dyadic.pos ht i) hg B
    rw [← Dyadic.half t i] at hs
    have hd : |f (i+1)| ≤ |f i| + |f i - f (i+1)| := by
      simpa using abs_sub (f i) (f i - f (i+1))
    have hm : step t (i+1) ≤ step t i := by
      rw [Dyadic.half]
      linarith only [Dyadic.pos ht i]
    have hk := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Dyadic.pos ht (i+1)).le hm hg.le) (mul_pos hB hR).le
    linarith only [ih,hy,hk,hd,congrArg (R*·) hs]

theorem total (ht : 0 < t) (hr : step t n ≤ R) (hg : 0 < γ) (hB : 0 < B)
    (h : ∀ i ≥ n, |f i - f (i+1)| ≤ B * R * (step t (i+1))^γ)
    (hf : Tendsto f atTop (𝓝 y)) (hd : |f n| ≤ D * R^γ * R) :
    |y| ≤ (D + coefficient B γ) * R^γ * R := by
  apply le_of_tendsto hf.abs
  filter_upwards [eventually_ge_atTop n] with j hj
  have hp := coefficient_pos hB hg
  have hs := Dyadic.pos ht j
  have hR := (Dyadic.pos ht n).trans_le hr
  have hh := series ht hr hg hB h hj
  exact (le_add_of_nonneg_right (by positivity)).trans (hh.trans (by linarith only [hd]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail
end
