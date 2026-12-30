module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Mass
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subdivide the short end at fixed base length. After rotating each
new step back to the initial direction, shrink its base and extend the
far end. This leaves a single stationary charge to estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open MeasureTheory Real Set
open Loop (patch)
open Loop.Ratio (radius)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {κ h d : ℝ} {n : ℕ}

def piece (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (κ h d : ℝ) :=
  span ξ M κ (-d) 0 h (π + π/2 - d)

theorem piece_charge (hM : Seamless M) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (hh : h ∈ Ioc 0 (π/2)) (hd : d ∈ Icc 0 h) :
    piece ξ M κ h d =
      chargeAt ξ (M (Physical.arc 0 h κ)) (M (Physical.arc (-d) h κ))
        (M (Physical.arc 0 (π + π/2 - d) κ \ closure (Physical.arc (-d) h κ))) := by
  have he : h ≤ π + π/2 - d := by linarith only [hh.2,hd.2,pi_pos]
  have hi : Physical.arc (-d) h κ ∩ Physical.arc 0 (π + π/2 - d) κ =
      Physical.arc 0 h κ :=
    (Physical.gap_one hκ).inter (neg_nonpos.mpr hd.1) hh.1.le he (by linarith)
  rw [piece,span,info_left hM (crossed hκ ..),hi]

theorem partition {P : ℕ → VonNeumannAlgebra H} {Y : VonNeumannAlgebra H}
    (v : Vacuum ξ) (hy : Apart (P n) Y) (hp : ∀ j < n, P j ≤ P (j+1)) :
    chargeAt ξ (P 0) (P n) Y ≤ ∑ j ∈ Finset.range n, chargeAt ξ (P j) (P (j+1)) Y := by
  have h (k : ℕ) (hk : k ≤ n) : P 0 ≤ P k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (hp k hk)
  induction n with
  | zero =>
    refine chargeAt_le fun F _ _ => ?_
    rw [change,sub_self,ENNReal.ofReal_zero]
    exact bot_le
  | succ n ih =>
    have hi := hp n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    refine (chargeAt_subadditive v.unit hy (h n (Nat.le_succ n)) hi).trans ?_
    exact add_le_add (ih (hy.mono hi le_rfl) (fun j hj => hp j (by omega))
      (fun k hk => h k (by omega))) le_rfl

variable (v : Vacuum ξ) (hM : Seamless M) (hκ : κ ∈ Ioo (1:ℝ) 2) (hr : Round ξ M)

include v hM hκ hr

private theorem piece_at {t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (ht' : t + d ≤ h)
    (hh : h ≤ π + π/2 - h) :
    span ξ M κ (-(t+d)) (-t) h (π + π/2 - h) ≤ piece ξ M κ h d := by
  have hp : 0 ≤ h := (add_nonneg ht hd).trans ht'
  have he : span ξ M κ (-(t+d)) (-t) h (π + π/2 - h) =
      span ξ M κ (-d) 0 (t+h) (t + (π + π/2 - h)) := by
    rw [← span_turn hr v.unit hκ (-t) (-d) 0 (t+h) (t + (π + π/2 - h))]
    congr 1 <;> ring
  have hu : t + (π + π/2 - h) ≤ π + π/2 - d := by linarith only [ht']
  rw [he,piece,span_right v hM hκ (neg_nonpos.mpr hd) hp (le_add_of_nonneg_left ht)
    ((add_le_add_right hh t).trans hu) (by linarith)]
  refine le_trans ?_ (le_add_left le_rfl)
  rw [span_right v hM hκ (neg_nonpos.mpr hd) (add_nonneg ht hp)
    (add_le_add_right hh t) hu (by linarith)]
  exact le_add_right le_rfl

private theorem subdivide (hd : 0 ≤ d) (hn : 0 < n) (hnd : n*d ≤ h)
    (hh : h ≤ π + π/2 - h) :
    span ξ M κ (-(n*d)) 0 h (π + π/2 - h) ≤ (n:ℝ≥0∞) * piece ξ M κ h d := by
  induction n, hn using Nat.le_induction with
  | base =>
    simpa only [Nat.cast_one,one_mul,zero_add,neg_zero] using
      piece_at v hM hκ hr hd le_rfl (by simpa using hnd : 0+d ≤ h) hh
  | succ n _ ih =>
    have hp : 0 ≤ (n:ℝ)*d := by positivity
    rw [Nat.cast_succ,add_mul,one_mul] at hnd
    have hb := ih ((le_add_of_nonneg_right hd).trans hnd)
    rw [Nat.cast_succ,add_mul,one_mul,Nat.cast_succ,add_mul,one_mul]
    rw [span_left v hM hκ (a' := -(n*d)) (neg_le_neg (le_add_of_nonneg_right hd))
      (neg_nonpos.mpr hp) ((add_nonneg hp hd).trans hnd) hh (by linarith only [hnd])]
    exact add_le_add hb (piece_at v hM hκ hr hd hp hnd hh)

theorem terminal_piece (hh : h ∈ Ioc 0 (π/2)) (hn : 0 < n) :
    terminalCharge ξ M κ h ≤ (n:ℝ≥0∞) * piece ξ M κ h (h/n) := by
  have hp : 0 < (n:ℝ) := by positivity
  have he := mul_div_cancel₀ h hp.ne'
  have hu := subdivide v hM hκ hr (div_nonneg hh.1.le hp.le) hn he.le
    (by linarith only [hh.2,pi_pos])
  rwa [he] at hu

omit hκ in
theorem mass_piece (hh : h ∈ Ioc 0 (π/2)) (hn : 0 < n) :
    mass ξ M h ≤ (n:ℝ≥0∞) * ∫⁻ z in patch,
      piece ξ (placed M (orbit z)) (radius z) h (h/n) := by
  rw [mass_eq,← lintegral_const_mul' _ _ (by simp : (n:ℝ≥0∞) ≠ ⊤)]
  refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo :
    MeasurableSet patch) fun z hz => ?_
  exact terminal_piece v (hM.placed (orbit_pos hz)) (ratio_mem hz) (hr.placed (orbit_pos hz)) hh hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
