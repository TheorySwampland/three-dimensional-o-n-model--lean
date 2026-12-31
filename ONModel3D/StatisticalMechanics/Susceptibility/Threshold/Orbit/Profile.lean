module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Cap
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Mesh

/-! The outer reading is centered at prediction radius `N i` and
dilated by `2^t`. The norm profile uses the original dyadic levels.
Its uniform norm bound supplies the missing first history estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter MeasureTheory QuantumFieldTheory.SpinField Critical NonGaussian Planar.Scaling
open Thermal.Bond (Observable State)
open Projection (dyadic rebase)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {N : ℕ → ℕ}

def reading (ν : State) (hS : IsRawField S) (f : RealTest) (hN : ∀ i, 0 < N i)
    (i t : ℕ) : Observable :=
  window ν hS f (s := 2^t * N i) (Nat.mul_pos (pow_pos (by decide) _) (hN i))

def profile (ν : State) (hS : IsRawField S) (f : RealTest) (hN : ∀ i, 0 < N i)
    (i t k : ℕ) : ℝ :=
  Projection.D ν (reading ν hS f hN i t) ((2:ℝ)^k * N i)

theorem profile_anti (ν : State) (hS : IsRawField S) (f : RealTest) (hN : ∀ i, 0 < N i)
    (i t : ℕ) : Antitone (profile ν hS f hN i t) :=
  Projection.dyadic_anti ν N (fun j => reading ν hS f hN j t) i

theorem profile_cap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) :
    ∃ W > (0:ℝ), ∀ i t k, profile ν hS f hN i t k ≤ W := by
  obtain ⟨W,hW,h⟩ := window_cap hν hS hf
  exact ⟨W,hW,fun i t k => (Projection.D_le ν (reading ν hS f hN i t) _).trans
    (h (s := 2^t * N i) (Nat.mul_pos (pow_pos (by decide) _) (hN i)))⟩

theorem profile_rebase (ν : State) (hS : IsRawField S) (f : RealTest) (hN : ∀ i, 0 < N i)
    (i t : ℕ → ℕ) (r j : ℕ) :
    dyadic ν (rebase (N ∘ i) t) (fun r => reading ν hS f hN (i r) (t r)) r j =
      profile ν hS f hN (i r) (t r) (t r+j) :=
  Projection.rebase_dyadic (N ∘ i) t (fun r => reading ν hS f hN (i r) (t r)) r j

/-- Extending the history down to the true support costs at most `W/c`.
The same constant works for all starting levels. -/
theorem History.extend {d : ℕ → ℝ} {t k : ℕ} {B c C W : ℝ}
    (h : History d (t+1) k B c C) (hB : 1 ≤ B) (hc : 0 < c) (hW : 0 ≤ W)
    (hw : d t ≤ W) :
    History d t k B c (max C (W/c)) := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hd := pos_of_mul_pos_right (hc.trans_le h.start) (pow_nonneg hb _)
  have hs : c ≤ B^(k-t) * d k := h.start.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hB (Nat.sub_le_sub_left (Nat.le_succ _) k)) hd.le)
  refine ⟨hs,fun l hl hlk => ?_⟩
  rcases hl.eq_or_lt with rfl|ht
  · rw [mul_assoc]
    have hw' : W ≤ max C (W/c) * c := (div_le_iff₀ hc).mp (le_max_right _ _)
    exact hw.trans (hw'.trans (mul_le_mul_of_nonneg_left hs
      ((div_nonneg hW hc.le).trans (le_max_right _ _))))
  exact (h.compare l ht hlk).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hb _)) hd.le)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
end
