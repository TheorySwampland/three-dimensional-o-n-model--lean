module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Charge
import Mathlib.Tactic.Linarith

/-! # A linear upper bound at the sampled angles

Only a single summand of the nonnegative shoulder cost is charged.
The absolute constant in the bound may depend on the window width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M B E : ℝ} {g : ℝ → ℝ → ℝ}
  {b : ℕ → ℝ} {U : ℕ → ℝ → ℝ} {V W : ℕ → ℝ → ℝ → ℝ}

def Sample (S : Finset Sweep.Site → ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ t : ℝ,
    (∫ s in Potential.band k, slope S (b j/2) (t+s)) ≤ C * ((j:ℝ)+1)

theorem one_debit (h : Shoulder S g b U) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j t,
      (∫ s in Potential.band k, U j (t+s)) ≤ D * ((j:ℝ)+1) := by
  obtain ⟨C,hC,hC'⟩ := h.sum k
  refine ⟨2*C,by positivity,fun j t => ?_⟩
  have hx := hC' (j+1) t
  rw [integral_finsetSum _ (fun i _ => h.localCost i t k), Nat.cast_succ] at hx
  have hi (i : ℕ) : 0 ≤ ∫ s in Potential.band k, U i (t+s) :=
    integral_nonneg fun s => h.nonneg _ _
  refine (Finset.single_le_sum (f := fun i => ∫ s in Potential.band k, U i (t+s))
    (fun i _ => hi i) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (hx.trans ?_)
  rw [mul_comm (2:ℝ) C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < (j:ℝ)+1+1), Nat.cast_nonneg (α := ℝ) j]

theorem sample (hs : StripEntropy S M) (hb : Potential.Aperture b B)
    (h : Shoulder S g b U) (hv : Potential.Variation V (g ∘ b) W)
    (hw : ∀ j x y, 0 ≤ W j x y) (hl : Potential.Power.Linear V)
    (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ E) : Sample S b := by
  obtain ⟨C,hC,hC'⟩ := charge_band hv hw hl
  obtain ⟨K,hK,hK'⟩ := strip_bound hs hx
  intro k
  obtain ⟨D,hD,hD'⟩ := one_debit h k
  let P := volume.real (Potential.band k) * (2*K)
  have hP : 0 ≤ P := mul_nonneg measureReal_nonneg (by positivity)
  refine ⟨C+P+4*D,by positivity,?_⟩
  filter_upwards [h.bound,(hb.small.mono_right nhdsWithin_le_nhds).eventually_le_const
    zero_lt_one] with j hj hj' t
  have hp := (hb.valid j).1
  have hg : IntegrableOn (fun s => g (b j) (t+s)) (Potential.band k) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      ((neg_nonpos.mpr (Nat.cast_nonneg k)).trans (Nat.cast_nonneg k))).mp
        (hv.integrable j t _ _)
  have hc : IntegrableOn (fun _ => 2*K) (Potential.band k) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hu := (h.localCost j t k).const_mul (4:ℝ)
  have e : (∫ s in Potential.band k, slope S (b j/2) (t+s)) ≤
      ∫ s in Potential.band k, g (b j) (t+s) + 2*K + 4 * U j (t+s) := by
    refine setIntegral_mono_on (slope_integrable hs (half_pos hp).le t k)
      ((hg.add hc).add hu) measurableSet_Icc ?_
    intro s _
    have hle := (mul_le_mul_of_nonneg_left (hK' (t+s)) hp.le).trans
      (mul_le_of_le_one_left hK hj')
    linarith only [hle,hK' (t+s),hj (t+s)]
  have hi : IntegrableOn (fun s => g (b j) (t+s) + 2*K) (Potential.band k) := hg.add hc
  rw [integral_add hi hu,integral_add hg hc,setIntegral_const,smul_eq_mul,integral_const_mul] at e
  have hg' := hC' j k t
  simp only [Function.comp_apply] at hg'
  change _ ≤ _ + P + _ at e
  linarith only [e,hg',hD' j t,mul_nonneg hP (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
