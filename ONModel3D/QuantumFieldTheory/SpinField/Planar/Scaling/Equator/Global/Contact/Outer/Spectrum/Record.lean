module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Spectrum.Compress
import Mathlib.Tactic.Ring

/-! # Averaging the small spectral weights over angular records -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum

open Filter MeasureTheory UniqueCFT.Entropy Prior Prior.Volume
open Plane (layer data sample block)
open Prior.Amplitude.Schmidt (mix)

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {m : Config} {V L : ℝ}

theorem branch (c : Cut n Z A B T)
    (hp : UniqueCFT.Entropy.weight (data (sample n)) (cell k Z m) ≠ 0)
    (hV : 0 < V) (hR : 4*(2*V) ≤ L) :
    loss (reduction (PinnedLaw (data (sample n)) (cell k Z m))
      (block k A) (block k B)) (reduction_posSemidef _ _ _) L ≤
      2 * defect n k ^ 2 + 2 * Real.exp (-V) + (2/V) * tail n Z A B T V m := by
  obtain ⟨f,g,hf,hg,pf,pg,df,dg,he⟩ := kernel_split c
  let a : Config → Config → ℝ := fun t x => f (blend (flat A) x (blend T t m))
  let b : Config → Config → ℝ := fun t y => g (blend (flat B) y (blend T t m))
  have hb (S : Finset Site) : Continuous fun p : Config × Config => blend S p.2 (blend T p.1 m) :=
    (continuous_blend S).comp (continuous_snd.prodMk ((continuous_fill_left T m).comp continuous_fst))
  have hab (t x y : Config) : a t x * b t y = kernel n Z A B T (blend T t (pair A B m x y)) := by
    change f _ * g _ = _
    rw [glue_left c df m x y t,glue_right c dg m x y t,he]
  have hm : mix ((cube n).law (flat Z) T m) a b = fun x y => wave n Z A B (pair A B m x y) := by
    funext x y
    rw [mix]
    simp only [hab]
    exact resolve_pair c m x y
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_kernel n Z A B T).continuousOn
  have i₁ := (cube n).law_probability (record_apart c).1 m
  have i₂ := (cube n).law_probability (flat_disjoint c.left) m
  have i₃ := (cube n).law_probability (flat_disjoint c.right) m
  have hε : 0 ≤ 9 * (rate n * width k) :=
    mul_nonneg (by norm_num) (mul_nonneg (rate_nonneg n) (width_nonneg k))
  have hw := wave_norm c m
  have hbound := compressed (τ := (cube n).law (flat Z) T m)
    (μ := (cube n).law (flat Z) (flat A) m) (ν := (cube n).law (flat Z) (flat B) m)
    (q := cell k A) (r := cell k B) (a := a) (b := b) (L := L) (V := V)
    (ε := 9 * (rate n * width k))
    (G := amplitude (PinnedLaw (data (sample n)) (cell k Z m)) (block k A) (block k B))
    (measurable_cell k A) (measurable_cell k B) (hf.comp (hb _)).measurable
    (hg.comp (hb _)).measurable (fun t x => (pf _).le) (fun t y => (pg _).le)
    (fun t x y => by
      rw [hab]
      exact (Real.le_norm_self _).trans (hL _ trivial))
    (by rw [hm]; exact hw) hε hV hR
    (fun i j => by
      rw [hm]
      have h := state_near c hp i j
      refine ⟨?_,h.1⟩
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.2)
  simp only [hab,hm] at hbound
  exact hbound

theorem record (c : Cut n Z A B T) (hV : 0 < V) (hR : 4*(2*V) ≤ L) (k : ℕ) :
    average n k Z A B L ≤ 2 * defect n k ^ 2 + 2 * Real.exp (-V) +
      (2/V) * (cube n).expect (above n Z A B T V) := by
  let D := (cube n).dens (flat Z)
  have cD : Continuous D := (cube n).continuous_dens _
  have pD (m : Config) : 0 < D m := (cube n).dens_pos _ _
  let K := 2 * defect n k ^ 2 + 2 * Real.exp (-V)
  let R := fun m => K + (2/V) * tail n Z A B T V m
  let S := fun p : UniqueCFT.Entropy.Pattern (block k Z) =>
    loss (reduction (PinnedLaw (data (sample n)) p) (block k A) (block k B))
      (reduction_posSemidef _ _ _) L
  have hR' : (fun m => D m * R m) = fun m =>
      K * D m + (2/V) * (D m * tail n Z A B T V m) := by
    funext m
    dsimp only [R]
    ring
  have c₂ : Continuous fun m => K * D m := continuous_const.mul cD
  have c₃ : Continuous fun m => (2/V) * (D m * tail n Z A B T V m) :=
    continuous_const.mul (continuous_tail c V)
  have cR : Continuous fun m => D m * R m := by
    rw [hR']
    exact c₂.add c₃
  have hb (p : UniqueCFT.Entropy.Pattern (block k Z)) :
      UniqueCFT.Entropy.weight (data (sample n)) p * S p ≤
        ∫ m in cell k Z ⁻¹' {p}, D m * R m ∂haar := by
    have hw := weight_cell c p
    by_cases hp : UniqueCFT.Entropy.weight (data (sample n)) p = 0
    · rw [hp,zero_mul]
      rw [hp] at hw
      have hz := (integral_eq_zero_iff_of_nonneg (fun m => (pD m).le)
        (integrable cD haar).integrableOn).mp hw.symm
      refine le_of_eq (Eq.symm (integral_eq_zero_of_ae ?_))
      filter_upwards [hz] with m hm
      change D m * R m = 0
      rw [show D m = 0 from hm,zero_mul]
    rw [hw,← integral_mul_const]
    refine setIntegral_mono_on ((integrable cD haar).mul_const _).integrableOn
      (integrable cR haar).integrableOn (measurable_slot k Z p) fun m hm => ?_
    obtain rfl : cell k Z m = p := hm
    exact mul_le_mul_of_nonneg_left (branch c hp hV hR) (pD m).le
  have h₁ : (∫ m, D m ∂haar) = 1 := (integral_mean _ (cube n).continuous).trans (cube n).one
  unfold average
  refine (Finset.sum_le_sum fun p _ => hb p).trans ?_
  rw [Prior.Amplitude.Schmidt.sum_cells (measurable_cell k Z) (integrable cR haar),hR',
    integral_add (integrable c₂ haar) (integrable c₃ haar),
    integral_const_mul,integral_const_mul,h₁,mul_one]
  have h₃ := average_tail c V
  change (∫ m, D m * tail n Z A B T V m ∂haar) = _ at h₃
  rw [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum
end
