module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Green
public import Mathlib.MeasureTheory.Measure.Prod

/-! Paths of a potential kernel with a fixed number of marks, as kernels in both end points with values in the extended half line. A change of the mark density by a small multiple of a common majorant changes the path by the same multiple. Marks centred at the terminal point give the iterated potential at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory
open Kernel (Space Green)
open scoped ENNReal

variable {K φ ψ S N f w H : Space → ℝ≥0∞} {n : ℕ} {x b : Space} {κ : ℝ≥0∞}

/-- One potential step on nonnegative readings. -/
def hop (K w H : Space → ℝ≥0∞) (x : Space) : ℝ≥0∞ := ∫⁻ y, K (x-y) * w y * H y

/-- The path from x to b with n marks of density φ between the end points. -/
def link (K φ : Space → ℝ≥0∞) : ℕ → Space → Space → ℝ≥0∞
  | 0, x, b => K (x-b)
  | n+1, x, b => ∫⁻ y, K (x-y) * φ y * link K φ n y b

/-- The path from the origin whose marks have density w. -/
def pulse (K w : Space → ℝ≥0∞) : ℕ → Space → ℝ≥0∞
  | 0 => K
  | n+1 => hop K w (pulse K w n)

theorem hop_measurable (hK : Measurable K) (hw : Measurable w) (hH : Measurable H) :
    Measurable (hop K w H) :=
  Measurable.lintegral_prod_right' (f := fun p : Space × Space => K (p.1-p.2) * w p.2 * H p.2)
    (by fun_prop)

theorem hops_measurable (hK : Measurable K) (hw : Measurable w) (hH : Measurable H) (n : ℕ) :
    Measurable ((hop K w)^[n] H) := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hop_measurable hK hw hH)

theorem link_measurable (hK : Measurable K) (hφ : Measurable φ) (n : ℕ) :
    Measurable fun p : Space × Space => link K φ n p.1 p.2 := by
  induction n with
  | zero => exact hK.comp (measurable_fst.sub measurable_snd)
  | succ n ih =>
    have h : Measurable fun p : (Space × Space) × Space =>
        K (p.1.1-p.2) * φ p.2 * link K φ n p.2 p.1.2 :=
      ((hK.comp (measurable_fst.fst.sub measurable_snd)).mul (hφ.comp measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk measurable_fst.snd))
    exact h.lintegral_prod_right'

theorem pulse_measurable (hK : Measurable K) (hw : Measurable w) (n : ℕ) :
    Measurable (pulse K w n) := by
  induction n with
  | zero => exact hK
  | succ n ih => exact hop_measurable hK hw ih

theorem link_mono (h : ∀ y, φ y ≤ ψ y) (n : ℕ) (x b : Space) :
    link K φ n x b ≤ link K ψ n x b := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih => exact lintegral_mono fun y => mul_le_mul' (mul_le_mul_right (h y) _) (ih y)

theorem link_congr (h : ∀ y, φ y = ψ y) (n : ℕ) (x b : Space) :
    link K φ n x b = link K ψ n x b := by rw [show φ = ψ from funext h]

/-- Read the terminal point by a density. -/
theorem link_read (hK : Measurable K) (hφ : Measurable φ) (hf : Measurable f) (n : ℕ) (x : Space) :
    (∫⁻ b, link K φ n x b * f b) = (hop K φ)^[n] (hop K f 1) x := by
  induction n generalizing x with
  | zero => exact lintegral_congr fun b => (mul_one _).symm
  | succ n ih =>
    have hm := link_measurable hK hφ n
    have h₁ (b : Space) : link K φ (n+1) x b * f b =
        ∫⁻ y, K (x-y) * φ y * link K φ n y b * f b := by
      refine (lintegral_mul_const _ ?_).symm
      exact ((hK.comp (measurable_const.sub measurable_id)).mul hφ).mul
        (hm.comp (measurable_id.prodMk measurable_const))
    simp_rw [h₁]
    rw [lintegral_lintegral_swap,Function.iterate_succ_apply',hop]
    · refine lintegral_congr fun y => ?_
      simp_rw [mul_assoc (K (x-y) * φ y)]
      have hq : Measurable fun b => link K φ n y b * f b :=
        (hm.comp (measurable_const.prodMk measurable_id)).mul hf
      rw [lintegral_const_mul _ hq,ih]
    · exact ((((hK.comp (measurable_const.sub measurable_snd)).mul (hφ.comp measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst))).mul (hf.comp measurable_fst)).aemeasurable

/-- A small change of all marks. -/
theorem link_perturb (hK : Measurable K) (hφ : Measurable φ)
    (hN : Measurable N) (h₁ : ∀ y, φ y ≤ N y) (h₂ : ∀ y, S y ≤ N y) (hκ : κ ≤ 1)
    (n : ℕ) (x b : Space) :
    link K (fun y => φ y + κ * S y) n x b ≤ link K φ n x b + κ * 3^n * link K N n x b := by
  induction n generalizing x with
  | zero => exact le_self_add
  | succ n ih =>
    have hm (ψ : Space → ℝ≥0∞) (hψ : Measurable ψ) :
        Measurable fun y => link K ψ n y b :=
      (link_measurable hK hψ n).comp (measurable_id.prodMk measurable_const)
    have hk : Measurable fun y => K (x-y) := hK.comp (measurable_const.sub measurable_id)
    have hp (y : Space) : K (x-y) * (φ y + κ * S y) * link K (fun y => φ y + κ * S y) n y b ≤
        K (x-y) * φ y * link K φ n y b + κ * 3^(n+1) * (K (x-y) * N y * link K N n y b) := by
      have h₃ : φ y + κ * S y ≤ 2 * N y := by
        rw [two_mul]
        exact add_le_add (h₁ y) (mul_le_of_le_one_left zero_le hκ |>.trans (h₂ y))
      calc K (x-y) * (φ y + κ * S y) * link K (fun y => φ y + κ * S y) n y b
          ≤ K (x-y) * (φ y + κ * S y) * (link K φ n y b + κ * 3^n * link K N n y b) :=
            mul_le_mul_right (ih y) _
        _ = K (x-y) * φ y * link K φ n y b + (κ * (K (x-y) * S y * link K φ n y b) +
            κ * 3^n * (K (x-y) * (φ y + κ * S y) * link K N n y b)) := by ring
        _ ≤ K (x-y) * φ y * link K φ n y b + (κ * (K (x-y) * N y * link K N n y b) +
            κ * 3^n * (K (x-y) * (2 * N y) * link K N n y b)) := by
          gcongr
          · exact h₂ y
          · exact link_mono h₁ n y b
        _ ≤ _ := by
          refine add_le_add le_rfl ?_
          have hc : (1:ℝ≥0∞) + 2*3^n ≤ 3^(n+1) := by
            have : (1:ℕ) + 2*3^n ≤ 3^(n+1) := by have := Nat.one_le_pow n 3 (by norm_num); omega
            exact_mod_cast this
          calc _ = κ * (1 + 2*3^n) * (K (x-y) * N y * link K N n y b) := by ring
            _ ≤ _ := by gcongr
    refine (lintegral_mono hp).trans_eq ?_
    have ha : Measurable fun y => K (x-y) * φ y * link K φ n y b := (hk.mul hφ).mul (hm φ hφ)
    have hb : Measurable fun y => K (x-y) * N y * link K N n y b := (hk.mul hN).mul (hm N hN)
    rw [lintegral_add_left ha,lintegral_const_mul _ hb]
    rfl

/-- Marks centred at the terminal point depend on the displacement only. -/
theorem link_center (hK : Measurable K) (hw : Measurable w) (c : ℝ≥0∞) (n : ℕ) (x b : Space) :
    link K (fun y => c * w (y-b)) n x b = c^n * pulse K w n (x-b) := by
  induction n generalizing x with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    have hp := pulse_measurable hK hw n
    rw [link,pulse,hop,← lintegral_const_mul _ (by fun_prop),
      ← lintegral_sub_right_eq_self (fun y => c^(n+1) * (K (x-b-y) * w y * pulse K w n y)) b]
    refine lintegral_congr fun y => ?_
    rw [ih,sub_sub_sub_cancel_right]
    ring

/-- The iterated potential of a reading at the origin, summed from the other end. -/
theorem pulse_read (hg : Green K) (hw : Measurable w) (hH : Measurable H) (n : ℕ) :
    (∫⁻ z, H z * (w z * pulse K w n z)) = (hop K w)^[n+1] H 0 := by
  have hK := hg.continuous.measurable
  induction n generalizing H with
  | zero =>
    refine lintegral_congr fun z => ?_
    rw [zero_sub,hg.neg]
    simp only [pulse]
    ring
  | succ n ih =>
    have hp := pulse_measurable hK hw n
    rw [Function.iterate_succ_apply,← ih (hop_measurable hK hw hH)]
    have h₁ (z : Space) : H z * (w z * pulse K w (n+1) z) =
        ∫⁻ u, H z * w z * (K (z-u) * w u * pulse K w n u) := by
      rw [lintegral_const_mul _ (by fun_prop),mul_assoc]; rfl
    simp_rw [h₁]
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun u => ?_
    rw [hop,← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun z => ?_
    rw [hg.swap u z]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
