module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Signed
import Mathlib.Tactic.Linarith

/-! # A logarithmic diagonal bound and the unabsorbed angular charge -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

def Logarithmic (V : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ j t, |V j t t| ≤ A * (1 + log ((j:ℝ)+1))

variable {S : Finset Sweep.Site → ℝ} {M B E : ℝ} {g : ℝ → ℝ → ℝ}
  {b : ℕ → ℝ} {U : ℕ → ℝ → ℝ} {V W : ℕ → ℝ → ℝ → ℝ}

theorem Logarithmic.linear (h : Logarithmic V) : Potential.Power.Linear V := by
  obtain ⟨A,hA,hA'⟩ := h
  refine ⟨A,hA,fun j t => (hA' j t).trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < (j:ℝ)+1)]

theorem Logarithmic.window (h : Logarithmic V)
    (hs : StripEntropy S M) (hb : Potential.Aperture b B)
    (hi : ∀ j t k, IntegrableOn (fun s => U j (t+s)) (Potential.band k))
    (hu : ∀ᶠ j in atTop, ∀ t, slope S (b j/2) t ≤ g (b j) t +
      Tube.reading S t + b j * Tube.reading S t + 4 * U j t)
    (hv : Potential.Variation V (g ∘ b) W) (hw : ∀ j x y, 0 ≤ W j x y)
    (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ E) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ t : ℝ,
      (∫ s in Potential.band k, slope S (b j/2) (t+s)) ≤
        C * (1 + log ((j:ℝ)+1)) + 4 * ∫ s in Potential.band k, U j (t+s) := by
  obtain ⟨A,hA,hA'⟩ := h
  obtain ⟨K,hK,hK'⟩ := strip_bound hs hx
  intro k
  let P := volume.real (Potential.band k) * (2*K)
  have hP : 0 ≤ P := mul_nonneg measureReal_nonneg (by positivity)
  refine ⟨2*A/π + P,by positivity,?_⟩
  have hk : -(k:ℝ) ≤ k := (neg_nonpos.mpr (Nat.cast_nonneg k)).trans (Nat.cast_nonneg k)
  filter_upwards [hu,(hb.small.mono_right nhdsWithin_le_nhds).eventually_le_const
    zero_lt_one] with j hj hj' t
  have hp := (hb.valid j).1
  have hg : IntegrableOn (fun s => g (b j) (t+s)) (Potential.band k) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hk).mp (hv.integrable j t _ _)
  have he : (∫ s in Potential.band k, g (b j) (t+s)) ≤ 2*A/π * (1+log ((j:ℝ)+1)) := by
    rw [Potential.band,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hk,
      intervalIntegral.integral_comp_add_left]
    apply le_of_mul_le_mul_left _ pi_pos
    refine (radial_charge hv hw j (add_le_add_right hk t)).trans ?_
    rw [← mul_assoc,mul_div_cancel₀ _ pi_pos.ne']
    linarith only [(abs_le.mp (hA' j (t+k))).2,(abs_le.mp (hA' j (t+ -(k:ℝ)))).1]
  have hf := slope_integrable hs (half_pos hp).le t k
  have hr := (hi j t k).const_mul (4:ℝ)
  have hm : (∫ s in Potential.band k, slope S (b j/2) (t+s) - g (b j) (t+s) -
      4 * U j (t+s)) ≤ ∫ _s in Potential.band k, 2*K := by
    refine integral_mono ((hf.sub hg).sub hr)
      (integrableOn_const measure_Icc_lt_top.ne) fun s => ?_
    have hle := (mul_le_mul_of_nonneg_left (hK' (t+s)) hp.le).trans
      (mul_le_of_le_one_left hK hj')
    linarith only [hle,hK' (t+s),hj (t+s)]
  have hh : IntegrableOn (fun s => slope S (b j/2) (t+s) - g (b j) (t+s))
      (Potential.band k) := hf.sub hg
  rw [integral_sub hh hr,integral_sub hf hg,integral_const_mul,setIntegral_const,
    smul_eq_mul] at hm
  change _ ≤ P at hm
  linarith only [hm,he,mul_nonneg hP
    (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
