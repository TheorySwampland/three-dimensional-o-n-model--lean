module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Sample
import Mathlib.Tactic.Linarith

/-! # Passing from sampled cuts to all apertures and arm lengths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {z : ℝ} {S : Finset Sweep.Site → ℝ} {M : ℝ}

theorem below (z : ℝ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ Ioc (0:ℝ) 1, ∃ j : ℕ, N ≤ j ∧
      Potential.opening z j / 2 ≤ u ∧ length (Potential.opening z j) ≤ u ∧
      (j:ℝ)+1 ≤ D * (1 + |log u|) := by
  refine ⟨(N:ℝ)+|z|+2,by positivity,fun u hu => ?_⟩
  let x := |z| + |log u|
  have hx : 0 ≤ x := by unfold x; positivity
  let j := N + ⌈x⌉₊
  have hlow : |z| + |log u| ≤ (j:ℝ) := by
    rw [show j = N + ⌈x⌉₊ from rfl, Nat.cast_add]
    exact (Nat.le_ceil x).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have he : z - 16*(j:ℝ) ≤ 16*log u := by
    linarith only [hlow,le_abs_self z,abs_nonneg z,neg_le_abs (log u)]
  refine ⟨j,Nat.le_add_right ..,?_,?_,?_⟩
  · refine (half_le_self (exp_pos (Window.aperture z j)).le).trans
      ((exp_le_exp.mpr ?_).trans_eq (exp_log hu.1))
    rw [Window.aperture]
    linarith only [he,log_nonpos hu.1.le hu.2]
  · rw [length,Potential.opening,rpow_def_of_pos (exp_pos _),log_exp,Window.aperture]
    refine (exp_le_exp.mpr ?_).trans_eq (exp_log hu.1)
    linarith only [he]
  · rw [show j = N + ⌈x⌉₊ from rfl,Nat.cast_add]
    have hh := Nat.ceil_lt_add_one hx
    unfold x at *
    linarith only [hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (abs_nonneg (log u)),
      mul_nonneg (abs_nonneg z) (abs_nonneg (log u)),abs_nonneg (log u)]

theorem slope_anti (hs : StripEntropy S M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (t : ℝ) : slope S b t ≤ slope S a t := by
  refine integral_mono_ae (integrable_fullCharge hs.site (Front.mask_valid (ha.trans hab)) _)
    (integrable_fullCharge hs.site (Front.mask_valid ha) _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hp : 0 ≤ fullCharge S (exp t) θ := by
    refine ge_of_tendsto (capCharge_tendsto hs.submod hs.site (exp_pos t) hθ) ?_
    filter_upwards [eventually_ge_atTop 0] with v hv
    exact capCharge_nonneg hs.submod hs.site (exp_pos t) hv hθ
  refine mul_le_mul_of_nonneg_right ?_ hp
  by_cases hb : min θ (π-θ) ∈ Ioi b
  · have h' : min θ (π-θ) ∈ Ioi a := Ioi_subset_Ioi hab hb
    rw [foldedWeight_eq _ hθ,foldedWeight_eq _ hθ,Front.mask,Front.mask,
      indicator_of_mem hb,indicator_of_mem h']
  rw [foldedWeight_eq (Front.mask b) hθ,Front.mask,indicator_of_notMem hb]
  exact (Front.mask_valid ha).nonneg 1 _

theorem Sample.budget (h : Sample S (Potential.opening z)) (hs : StripEntropy S M) :
    SlopeBudget S := by
  intro k
  obtain ⟨C,hC,hC'⟩ := h k
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC'
  obtain ⟨D,hD,hD'⟩ := below z N
  refine ⟨C*D,mul_nonneg hC hD,fun a ha t => ?_⟩
  obtain ⟨j,hj,hcut,_,hi⟩ := hD' a ha
  have hp : 0 ≤ Potential.opening z j / 2 := (half_pos (exp_pos _)).le
  have he := integral_mono (slope_integrable hs ha.1.le t k)
    (slope_integrable hs hp t k) (fun s => slope_anti hs hp hcut (t+s))
  rw [mul_assoc]
  exact he.trans ((hN j hj t).trans (mul_le_mul_of_nonneg_left hi hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
