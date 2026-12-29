module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Logarithmic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Block
import Mathlib.Tactic.Linarith

/-! The trial bound is already linear on the full range. Averaging the
next block leaves a logarithm at the first cut of the block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

private theorem doubling {T U : ℕ → ℝ} {C D R : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hN : 1 ≤ N)
    (ht : Monotone T) (hu : ∀ i, 0 ≤ U i)
    (hc : ∀ j : ℕ, N ≤ j → T j ≤ C * (1 + log ((j:ℝ)+1)) + 4 * U j)
    (hd : ∀ m : ℕ, N ≤ m → (∑ j ∈ Finset.range m, U j) ≤ D * (1 + R * ((m:ℝ)+1)))
    {m : ℕ} (hm : N ≤ m) :
    T m ≤ C * (1 + log ((m:ℝ)+m)) + 4 * D * (1+3*R) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hN.trans hm
  have hs : ∑ j ∈ Finset.Ico m (m+m), U j ≤ D * ((1+3*R) * m) := by
    have hp := hd (m+m) (hm.trans (Nat.le_add_right ..))
    rw [Nat.cast_add] at hp
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (fun j _ _ => hu j)).trans (hp.trans (mul_le_mul_of_nonneg_left ?_ hD))
    linarith only [hm',mul_le_mul_of_nonneg_left hm' hR]
  have he : (∑ _j ∈ Finset.Ico m (m+m), T m) ≤
      ∑ j ∈ Finset.Ico m (m+m), (C * (1 + log ((m:ℝ)+m)) + 4 * U j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp hj
    have hle : (j:ℝ)+1 ≤ (m:ℝ)+m := by exact_mod_cast hj'
    exact (ht hj).trans ((hc j (hm.trans hj)).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (log_le_log (by positivity) hle)) hC) le_rfl))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Nat.card_Ico,
    Nat.add_sub_cancel,nsmul_eq_mul,nsmul_eq_mul,← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm')
  linarith only [he,hs]

private theorem shifted_log (N j : ℕ) :
    log (((N+j:ℕ):ℝ) + (N+j:ℕ)) ≤ ((N:ℝ)*2+1) + log ((j:ℝ)+1) := by
  have ht : (((N+j:ℕ):ℝ) + (N+j:ℕ)) ≤ ((N:ℝ)*2+2) * ((j:ℝ)+1) := by
    simp only [Nat.cast_add]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) j)]
  by_cases h : N+j = 0
  · simp only [h,Nat.cast_zero,add_zero,log_zero]
    exact add_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hp : 0 < (((N+j:ℕ):ℝ) + (N+j:ℕ)) := by positivity
  refine (log_le_log hp ht).trans ?_
  rw [log_mul (by positivity) (by positivity)]
  exact add_le_add (by linarith only [log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ)*2+2)]) le_rfl

variable {b : ℕ → ℝ} {U : ℕ → ℝ → ℝ} {B : ℝ}

theorem Sample.logarithmic (h : Sample S b) (hs : StripEntropy S M) (hb : Potential.Aperture b B)
    (hu : ∀ j t, 0 ≤ U j t)
    (hd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ t : ℝ,
      (∫ s in Potential.band k, slope S (b j/2) (t+s)) ≤
        C * (1+log ((j:ℝ)+1)) + 4 * ∫ s in Potential.band k, U j (t+s))
    (hblock : Block S b U) :
    ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ j t,
      (∫ s in Potential.band k, slope S (b j/2) (t+s)) ≤
        D * (1+log ((j:ℝ)+1)) := by
  intro k
  obtain ⟨C,hC,hc⟩ := hd k
  obtain ⟨D,hD,hd'⟩ := hblock k
  obtain ⟨E,hE,he⟩ := h k
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hc.and he))
  have hn := (hN N le_rfl).1
  let R := 2*E
  have hR : 0 ≤ R := by unfold R; positivity
  let K := C*((N:ℝ)*2+1) + 4*D*(1+3*R)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨C+K,add_nonneg hC hK,fun j t => ?_⟩
  let T (i : ℕ) := ∫ s in Potential.band k, slope S (b i/2) (t+s)
  have ht : Monotone T := by
    intro i j hij
    refine integral_mono (slope_integrable hs (half_pos (hb.valid i).1).le t k)
      (slope_integrable hs (half_pos (hb.valid j).1).le t k) (fun s =>
        slope_anti hs (half_pos (hb.valid j).1).le (div_le_div_of_nonneg_right (hb.order hij)
          zero_le_two) (t+s))
  have hh (i : ℕ) : T i ≤ R * ((N:ℝ)+i) := by
    have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hn
    refine (ht (Nat.le_add_left i N)).trans (((hN (N+i) (Nat.le_add_right ..)).2.2 t).trans ?_)
    rw [Nat.cast_add]
    unfold R
    linarith only [mul_le_mul_of_nonneg_left h₁ hE,
      mul_nonneg hE (Nat.cast_nonneg (α := ℝ) i)]
  let W (i : ℕ) := ∫ s in Potential.band k, U i (t+s)
  have hw (i : ℕ) : 0 ≤ W i := integral_nonneg fun _ => hu ..
  have ha := doubling (U := W) hC hD hR hn ht hw (fun i hi => (hN i hi).2.1 t)
    (hd' t N hn R hR hh) (Nat.le_add_right N j)
  refine (ht (Nat.le_add_left j N)).trans (ha.trans ?_)
  have h₁ := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j))
  have h₂ := mul_le_mul_of_nonneg_left (shifted_log N j) hC
  change _ ≤ (C+K) * (1+log ((j:ℝ)+1))
  have h₃ := mul_nonneg hK h₁
  unfold K at *
  linarith only [h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
