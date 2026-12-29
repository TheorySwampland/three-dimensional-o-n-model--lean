module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Signed
import Mathlib.Tactic.Linarith

/-! # Absolute radial charge on a compact time window

After absorption, the slope bound supplies the trial majorant for the
shoulder sum. Ordering the free slope then fills the gaps between the
sampled angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M B z : ℝ} {g : ℝ → ℝ → ℝ}
    {b : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

def Absolute (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ,
    (∫ s in Potential.band k, |g a (t+s)|) ≤ C * (1 + |log a|)

theorem Block.single (h : Block S b U) (hs : StripEntropy S M)
    (hb : Potential.Aperture b B) (hu : ∀ j t, 0 ≤ U j t) (hd : Signed S g b U) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ, ∀ t : ℝ,
      (∫ s in Potential.band k, U j (t+s)) ≤ A * ((j:ℝ)+1) := by
  obtain ⟨C,hC,hC'⟩ := h.sample hs hb hu hd k
  obtain ⟨D,hD,hD'⟩ := h k
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC'
  let R := C * ((N:ℝ)+1)
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨D*(1+2*R),by positivity,fun j t => ?_⟩
  have he (i : ℕ) : (∫ s in Potential.band k, slope S (b i/2) (t+s)) ≤
      R * (((1:ℕ):ℝ)+i) := by
    have hp (l : ℕ) := (half_pos (hb.valid l).1).le
    have hle := integral_mono (slope_integrable hs (hp i) t k)
      (slope_integrable hs (hp (N+i)) t k) (fun s => slope_anti hs (hp _)
        (div_le_div_of_nonneg_right (hb.order (Nat.le_add_left i N)) zero_le_two) (t+s))
    refine hle.trans ((hN (N+i) (Nat.le_add_right ..) t).trans ?_)
    unfold R
    rw [Nat.cast_one,Nat.cast_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) i)]
  have hsum := hD' t 1 le_rfl R hR he (j+1) (Nat.succ_pos j)
  have hi (i : ℕ) : 0 ≤ ∫ s in Potential.band k, U i (t+s) :=
    integral_nonneg fun _ => hu _ _
  refine (Finset.single_le_sum (f := fun i => ∫ s in Potential.band k, U i (t+s))
    (fun i _ => hi i) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (hsum.trans ?_)
  rw [Nat.cast_succ,mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD
  linarith only [Nat.cast_nonneg (α := ℝ) j,mul_nonneg hR (Nat.cast_nonneg (α := ℝ) j)]

theorem Block.absolute (h : Block S (Potential.opening z) U) (hs : StripEntropy S M)
    (hb : Potential.Aperture (Potential.opening z) B) (hu : ∀ j t, 0 ≤ U j t)
    (hd : Signed S g (Potential.opening z) U)
    (ho : ∀ t, AntitoneOn (fun u => g u t) (Ioc (0:ℝ) B))
    (hi : ∀ u t k, IntegrableOn (fun s => g u (t+s)) (Potential.band k)) : Absolute g := by
  intro k
  obtain ⟨A,hA,hA'⟩ := h.single hs hb hu hd k
  obtain ⟨C,hC,hC'⟩ := hd k
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC'
  obtain ⟨D,hD,hD'⟩ := below z N
  let b := Potential.opening z
  let F := C+8*A
  have hF : 0 ≤ F := by unfold F; positivity
  have hs' (j : ℕ) (hj : N ≤ j) (t : ℝ) :
      (∫ s in Potential.band k, |g (b j) (t+s)|) ≤ F * ((j:ℝ)+1) := by
    unfold F b
    linarith only [(hN j hj t).2,hA' j t]
  refine ⟨4*F*D,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (hb.valid N).1,Ioc_mem_nhdsGT zero_lt_one] with a ha ha' t
  have hp : a/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos ha.1,(half_le_self ha.1.le).trans ha'.2⟩
  obtain ⟨j,hj,hbelow,_,hindex⟩ := hD' (a/2) hp
  have hx : b j ≤ a := by unfold b; linarith only [hbelow]
  have haB : a ∈ Ioc (0:ℝ) B := ⟨ha.1,ha.2.trans (hb.valid N).2⟩
  have hlo : (∫ s in Potential.band k, |g a (t+s)|) ≤
      ∫ s in Potential.band k, |g (b N) (t+s)| + |g (b j) (t+s)| := by
    refine integral_mono (hi a t k).abs ((hi _ t k).abs.add (hi _ t k).abs) fun s => ?_
    apply abs_le.mpr
    constructor
    · exact (neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans
        ((neg_abs_le _).trans (ho _ haB (hb.valid N) ha.2))
    exact (ho _ (hb.valid j) haB hx).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  rw [integral_add (hi (b N) t k).abs (hi (b j) t k).abs] at hlo
  have hlog : 1 + |log (a/2)| ≤ 2 * (1+|log a|) := by
    rw [log_div ha.1.ne' two_ne_zero,abs_of_nonpos (by
      linarith only [log_nonpos ha.1.le ha'.2,log_nonneg (by norm_num : (1:ℝ) ≤ 2)] :
      log a - log 2 ≤ 0)]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),neg_le_abs (log a),
      abs_nonneg (log a)]
  have hw := hindex.trans (mul_le_mul_of_nonneg_left hlog hD)
  have h₁ := mul_le_mul_of_nonneg_left hw hF
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (N:ℝ) ≤ j) hF
  linarith only [hlo,hs' N le_rfl t,hs' j hj t,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
