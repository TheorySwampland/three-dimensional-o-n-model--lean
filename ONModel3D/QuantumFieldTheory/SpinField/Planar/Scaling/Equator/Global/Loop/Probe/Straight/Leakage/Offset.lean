module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Index
import Mathlib.Tactic.Linarith

/-! # The angular bound without a prior uniform shoulder estimate

A fixed window bounds all the cuts by its full contact integral. The
prefix estimate then removes this bound using one offset for every
window of the same width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M B : ℝ} {b : ℕ → ℝ} {U : ℕ → ℝ → ℝ}

private theorem slope_start (hs : StripEntropy S M) (hb : Potential.Aperture b B)
    (t : ℝ) (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ,
      (∫ s in Potential.band k, slope S (b j/2) (t+s)) ≤ A := by
  have hi : IntegrableOn (fun s => exp (t+s) * contactRate S (exp (t+s))) (Potential.band k) :=
    ((ceiling_continuous hs).comp
      (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨max 0 (∫ s in Potential.band k, exp (t+s) * contactRate S (exp (t+s))),
    le_max_left ..,fun j => le_max_of_le_right ?_⟩
  have hp := (half_pos (hb.valid j).1).le
  refine integral_mono (slope_integrable hs hp t k) hi fun s => ?_
  rw [slope_eq hs hp]
  exact (front_law hs hp _).slope_bound

theorem Block.sample_of_bound (h : Block S b U) (hs : StripEntropy S M)
    (hb : Potential.Aperture b B) (hu : ∀ j t, 0 ≤ U j t)
    (hc : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ t : ℝ,
      (∫ s in Potential.band k, slope S (b j/2) (t+s)) ≤
        C * ((j:ℝ)+1) + 4 * ∫ s in Potential.band k, U j (t+s)) : Sample S b := by
  intro k
  obtain ⟨C,hC,hC'⟩ := hc k
  obtain ⟨D,hD,hD'⟩ := h k
  obtain ⟨m,hm₀⟩ := eventually_atTop.mp hC'
  let N := max (m+1) ⌈24*D⌉₊
  have hN : 1 ≤ N := (show 1 ≤ m+1 from Nat.succ_pos m).trans (le_max_left ..)
  have hN' : 24*D ≤ (N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  have hN'' (i : ℕ) (hi : N ≤ i) := hm₀ i ((Nat.le_succ m).trans
    ((le_max_left ..).trans hi))
  refine ⟨2*(4*C+8*D),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj t
  let T (i : ℕ) := ∫ s in Potential.band k, slope S (b i/2) (t+s)
  let E (i : ℕ) := ∫ s in Potential.band k, U i (t+s)
  have hm : Monotone T := by
    intro i l hil
    have hp (m : ℕ) := (half_pos (hb.valid m).1).le
    exact integral_mono (slope_integrable hs (hp i) t k) (slope_integrable hs (hp l) t k)
      (fun s => slope_anti hs (hp l) (div_le_div_of_nonneg_right (hb.order hil) zero_le_two) _)
  have he (i : ℕ) : 0 ≤ E i := integral_nonneg fun _ => hu _ _
  have hd := absorb hC hD hN hN' hm he (slope_start hs hb t k)
    (fun i hi => hN'' i hi t) (hD' t N hN) j
  refine hd.trans ?_
  rw [mul_comm (2:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [(Nat.cast_le.mpr hj : (N:ℝ) ≤ j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
