module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each source is propagated for exactly the number of remaining
steps, including the initial vector at index zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

variable {x : Base β K p}

variable {L : Submodule ℝ (Hilbert p)} {H : ℝ} {N : ℕ}
    {R F : ℕ → Hilbert p}

section

def history (x : Base β K p) (R : ℕ → Hilbert p) (j : ℕ) :=
  ∑ i ∈ range (j+1), (x.step^(j-i)) (R i)

theorem history_succ (x : Base β K p) (R : ℕ → Hilbert p) (j : ℕ) :
    history x R (j+1) = x.step (history x R j) + R (j+1) := by
  rw [history,sum_range_succ,Nat.sub_self,pow_zero,one_apply_eq_self,history,map_sum]
  refine congrArg (· + R (j+1)) (sum_congr rfl fun i hi => ?_)
  rw [show j+1-i=j-i+1 by have := mem_range.mp hi; omega,pow_succ',mul_apply_eq_comp]

theorem unroll (h₀ : F 0 = R 0) (h : ∀ j, F (j+1) = x.step (F j) + R (j+1)) (j : ℕ) :
    F j = history x R j := by
  induction j with
  | zero => simpa only [history,Nat.zero_add,sum_range_one,Nat.sub_zero,pow_zero,one_apply_eq_self] using h₀
  | succ j ih => rw [h,ih,history_succ]

def pace (c b : ℝ) := min (c/2) b

theorem pace_pos (hc : 0 < c) (hb : 0 < b) : 0 < pace c b :=
  lt_min (half_pos hc) hb

theorem one_term (hH : 0 ≤ H) (hD : 0 ≤ D) (hi : i ≤ j) :
    H*exp (-(c/2*((j-i:ℕ):ℝ)))*(D*exp (-(b*i))) ≤ H*D*exp (-(pace c b*j)) := by
  rw [mul_mul_mul_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hH hD)
  have hl := mul_le_mul_of_nonneg_right (show pace c b ≤ c/2 from min_le_left _ _)
    (Nat.cast_nonneg (j-i) : (0:ℝ) ≤ (j-i:ℕ))
  have hr := mul_le_mul_of_nonneg_right (show pace c b ≤ b from min_le_right _ _)
    (Nat.cast_nonneg i : (0:ℝ) ≤ i)
  rw [Nat.cast_sub hi] at hl ⊢
  linarith only [hl,hr]

theorem many_terms (hC : 0 ≤ C) (hd : 0 < d) :
    ∃ B > (0:ℝ), ∀ j : ℕ, ((range (j+1)).card:ℝ)*(C*exp (-(d*j))) ≤
      B*exp (-(d/2*j)) := by
  obtain ⟨H,hH,ht⟩ := power_decay 1 hd
  refine ⟨(1+C)*H,by positivity,fun j => ?_⟩
  have hh := ht j (Nat.cast_nonneg _)
  rw [pow_one] at hh
  rw [card_range,Nat.cast_add,Nat.cast_one,add_comm (j:ℝ),mul_left_comm,mul_assoc (1+C)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hh (by positivity) (by positivity)

end

/-! The propagated errors may be decomposed independently. Only
linearity of the low subspace is used to add the low parts. -/

section

theorem Damping.history (h : Damping x L k a c C) (hs : Cut m a c C d H N)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hd : 0 < d) (hk : 2 ≤ k)
    (ha : ∀ i, Admitted x (R i))
    (hf : ∀ i : ℕ, Slim x.strict (4*k) d (D*exp (-(b*i))) (R i)) (j : ℕ) :
    ∃ W ∈ L, NormLE p k (((range (j+1)).card:ℝ)*(H*D*exp (-(pace c b*j))))
      (Spectrum.history x R j - W) := by
  choose Z hz hZ using fun i => h.extend hs hd hk (ha i) (hf i) (j-i)
  refine ⟨∑ i ∈ range (j+1), Z i,L.sum_mem fun i _ => hz i,?_⟩
  rw [Spectrum.history,← sum_sub_distrib]
  refine NormLE.sum _ (by omega) fun i hi => ?_
  exact (hZ i).mono (one_term hH hD (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem Damping.propagated (h : Damping x L k a c C) (hs : Cut m a c C d H N)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hd : 0 < d) (hk : 2 ≤ k)
    (ha : ∀ i, Admitted x (R i))
    (hf : ∀ i : ℕ, Slim x.strict (4*k) d (D*exp (-(b*i))) (R i))
    (h₀ : F 0 = R 0) (hF : ∀ j, F (j+1) = x.step (F j) + R (j+1))
    (ht : ∀ j : ℕ, ((range (j+1)).card:ℝ)*(H*D*exp (-(pace c b*j))) ≤
      B*exp (-(pace c b/2*j))) (j : ℕ) :
    ∃ W ∈ L, NormLE p k (B*exp (-(pace c b/2*j))) (F j - W) := by
  rw [unroll h₀ hF]
  obtain ⟨W,hw,he⟩ := h.history hs hH hD hd hk ha hf j
  exact ⟨W,hw,he.mono (ht j)⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum
end
