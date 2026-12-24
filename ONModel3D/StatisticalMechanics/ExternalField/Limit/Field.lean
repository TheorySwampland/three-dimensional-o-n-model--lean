module

public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! Response of the logarithmic window expectation to an additional
nonnegative field along the distinguished axis. The second mixed
difference of the pressure is a covariance along the segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit

open MeasureTheory
open scoped Topology

variable {N : ℕ+} {β h r c C D : ℝ} {Λ S : Finset Site} {z l : Profile N} {a e : Fin N}
  {q p : Site → ℝ}

theorem abs_mixed_difference_le {I : Type*} [Fintype I] {H Y W : (I → Spin N) → ℝ}
    (hH : Continuous H) (hY : Continuous Y) (hW : Continuous W) {B : ℝ}
    (hb : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      |LeeYang.covariance (fun σ => H σ + t * Y σ + s * W σ) Y W| ≤ B) :
    |(Real.log (LeeYang.partition fun σ => H σ + W σ + 1 * Y σ) -
        Real.log (LeeYang.partition fun σ => H σ + 1 * Y σ)) -
      (Real.log (LeeYang.partition fun σ => H σ + W σ + 0 * Y σ) -
        Real.log (LeeYang.partition fun σ => H σ + 0 * Y σ))| ≤ B := by
  let d (t : ℝ) := Real.log (LeeYang.partition fun σ => H σ + W σ + t * Y σ) -
    Real.log (LeeYang.partition fun σ => H σ + t * Y σ)
  let m (t s : ℝ) := LeeYang.mean (fun σ => H σ + t * Y σ + s * W σ) Y
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖m t 1 - m t 0‖ ≤ B := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun s => LeeYang.covariance (fun σ => H σ + t * Y σ + s * W σ) Y W) ?_ ?_
    · intro s _
      exact (LeeYang.mean_deriv (hH.add (continuous_const.mul hY)) hY hW s).hasDerivWithinAt
    · intro s hs
      exact hb s ⟨hs.1, hs.2.le⟩ t ht
  have hd (t : ℝ) : HasDerivAt d (m t 1 - m t 0) t := by
    have h1 := (LeeYang.log_partition_deriv (hH.add hW) hY t).sub
      (LeeYang.log_partition_deriv hH hY t)
    convert h1 using 2
    · refine congrArg (LeeYang.mean · Y) (funext fun σ => ?_)
      simp only [Pi.add_apply]
      ring
    · refine congrArg (LeeYang.mean · Y) (funext fun σ => ?_)
      ring
  exact norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) fun t ht => hm t ⟨ht.1, ht.2.le⟩

/-- The estimate of `HasMixedDecay` at one mass with its two constants. -/
def MixedBound (N : ℕ+) (β κ c C : ℝ) : Prop :=
  ∀ a e : Fin N, a ≠ e → ∀ (Λ : Finset Site) (w A : Profile N), Admissible a e κ w A →
    ∀ x y : ↥Λ, ∀ j k : Fin N, j ≠ a → k ≠ a → ∀ m ∈ Set.Icc 1 2, ∀ n ∈ Set.Icc 1 2,
      |LeeYang.covariance (action β Λ w A)
        (fun η => ((η x).val j)^m) (fun η => ((η y).val k)^n)| ≤
          C * Real.exp (-(c * length (x.val - y.val)))

/-- Logarithm of the window expectation when the field strength is `q`. -/
def excess (β : ℝ) (e : Fin N) (Λ : Finset Site) (q : Site → ℝ) (z l : Profile N) : ℝ :=
  pressure β Λ (ramp e q + z) l - pressure β Λ (ramp e q) 0

theorem gain_eq (β : ℝ) (e : Fin N) (h : ℝ) (Λ : Finset Site) (z l : Profile N) :
    gain β e h Λ z l = excess β e Λ (fun _ => h) z l := rfl

theorem admissible_line (hae : a ≠ e) (hr : 0 ≤ r) (hrh : 16 * r ≤ h) (hw : IsWindow a r S z l)
    (hq : ∀ x, h ≤ q x) (hp : ∀ x, 0 ≤ p x) {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) : Admissible a e (h/2) (ramp e q + t • ramp e p + s • z) (s • l) where
  axis_field x := by simp [ramp, hae, hw.axis_field]
  axis_pin x := by simp [hw.axis_pin]
  pin_nonneg x j := mul_nonneg hs.1 (hw.pin_mem x j).1
  mass x := by
    have h1 := (abs_le.mp (hw.field_le x e)).1
    have h2 := (hw.pin_mem x e).2
    have h3 : -r ≤ s * z x e := by nlinarith only [hs.1, hs.2, h1, hr]
    have h4 : s * l x e ≤ r := by nlinarith only [hs.1, hs.2, h2, hr]
    have h5 := mul_nonneg ht (hp x)
    simp only [Pi.add_apply, Pi.smul_apply, ramp, ite_true, smul_eq_mul]
    linarith only [h3, h4, h5, hq x, hrh, hr]

theorem excess_change (hm : MixedBound N β (h/2) c C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hae : a ≠ e)
    (hr : 0 ≤ r) (hrh : 16 * r ≤ h) (hw : IsWindow a r S z l) (hq : ∀ x, h ≤ q x)
    (hp : ∀ x, 0 ≤ p x)
    (hD : ∀ x ∈ Λ, p x ≠ 0 → ∀ y ∈ S, D ≤ length (x - y)) :
    |excess β e Λ (q + p) z l - excess β e Λ q z l| ≤
      (∑ x : ↥Λ, p x.val) * (S.card * (N * (2 * r)) * (C * Real.exp (-(c * D)))) := by
  let H := action β Λ (ramp e q) (0 : Profile N)
  let Y := source Λ (ramp e p) (0 : Profile N)
  let W := source Λ z l
  have hline (s t : ℝ) : action β Λ (ramp e q + t • ramp e p + s • z) (s • l) =
      fun η => H η + t * Y η + s * W η := by
    have h1 := action_line (Λ := Λ) β (ramp e q) 0 (ramp e p) 0 t
    have h2 := action_line (Λ := Λ) β (ramp e q + t • ramp e p) 0 z l s
    rw [smul_zero, add_zero] at h1
    rwa [zero_add, h1] at h2
  have hb (s) (hs : s ∈ Set.Icc (0:ℝ) 1) (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |LeeYang.covariance (fun σ => H σ + t * Y σ + s * W σ) Y W| ≤
        (∑ x : ↥Λ, p x.val) * (S.card * (N * (2 * r)) * (C * Real.exp (-(c * D)))) := by
    rw [← hline]
    refine (abs_covariance_source_le (continuous_action _ _ _ _) hr (E := C * Real.exp (-(c * D)))
      (by positivity) hw p ?_).trans_eq ?_
    · intro x y hx hy j hj n hn
      have h1 := hm a e hae Λ _ _ (admissible_line hae hr hrh hw hq hp hs ht.1) x y e j
        hae.symm hj 1 (by norm_num) n hn
      simp only [pow_one] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC)
      exact mul_le_mul_of_nonneg_left (hD x.val x.property hx y.val hy) hc
    · exact congrArg (· * _) (Finset.sum_congr rfl fun x _ => abs_of_nonneg (hp x.val))
  have hh := abs_mixed_difference_le (continuous_action _ _ _ _) (continuous_source _ _ _)
    (continuous_source _ _ _) hb
  have e1 : action β Λ (ramp e (q + p) + z) l = fun η => H η + W η + 1 * Y η := by
    have h1 := hline 1 1
    rw [one_smul, one_smul, one_smul] at h1
    rw [ramp_add, h1]
    funext η
    ring
  have e2 : action β Λ (ramp e (q + p)) 0 = fun η => H η + 1 * Y η := by
    have h1 := hline 0 1
    rw [one_smul, zero_smul, zero_smul, add_zero] at h1
    rw [ramp_add, h1]
    funext η
    ring
  have e3 : action β Λ (ramp e q + z) l = fun η => H η + W η + 0 * Y η := by
    have h1 := hline 1 0
    rw [one_smul, one_smul, zero_smul, add_zero] at h1
    rw [h1]
    funext η
    ring
  have e4 : action β Λ (ramp e q) 0 = fun η => H η + 0 * Y η := by
    funext η
    rw [zero_mul, add_zero]
  unfold excess pressure
  rw [e1, e2, e3, e4]
  exact hh

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit
end
