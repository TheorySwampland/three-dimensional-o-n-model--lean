module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Master
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Average the loss of small spectral weights over all records in
one thermal cube. At large thresholds the matrix dimension suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Spectrum

open Filter MeasureTheory UniqueCFT.Entropy
open Equator.Plane (layer data block)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (glue_left glue_right cell measurable_cell width width_nonneg
  Config blend continuous_blend pair flat_disjoint record_apart continuous_fill_left
  haar integrable integral_mean measurable_slot card_pattern)
open Equator.Prior.Amplitude.Schmidt (mix)
open Equator.Contact.Outer.Spectrum (loss compressed)

variable (β : ℝ)

def average (n k : ℕ) (Z A B : Finset Sweep.Site) (L : ℝ) : ℝ :=
  ∑ z : UniqueCFT.Entropy.Pattern (block k Z), UniqueCFT.Entropy.weight (data (sample β n)) z *
    loss (reduction (PinnedLaw (data (sample β n)) z) (block k A) (block k B))
      (reduction_posSemidef _ _ _) L

section

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {m : Config} {V L : ℝ}

theorem branch (c : Cut n Z A B T)
    (hp : UniqueCFT.Entropy.weight (data (sample β n)) (cell k Z m) ≠ 0)
    (hV : 0 < V) (hR : 4*(2*V) ≤ L) :
    loss (reduction (PinnedLaw (data (sample β n)) (cell k Z m))
      (block k A) (block k B)) (reduction_posSemidef _ _ _) L ≤
      2 * defect β n k ^ 2 + 2 * Real.exp (-V) + (2/V) * tail β n Z A B T V m := by
  obtain ⟨f,g,hf,hg,pf,pg,df,dg,he⟩ := kernel_split β c
  let a : Config → Config → ℝ := fun t x => f (blend (flat A) x (blend T t m))
  let b : Config → Config → ℝ := fun t y => g (blend (flat B) y (blend T t m))
  have hb (S : Finset Site) : Continuous fun p : Config × Config => blend S p.2 (blend T p.1 m) :=
    (continuous_blend S).comp (continuous_snd.prodMk ((continuous_fill_left T m).comp continuous_fst))
  have hab (t x y : Config) : a t x * b t y = kernel β n Z A B T (blend T t (pair A B m x y)) := by
    change f _ * g _ = _
    rw [glue_left c df m x y t,glue_right c dg m x y t,he]
  have hm : mix ((cube β n).law (flat Z) T m) a b = fun x y => wave β n Z A B (pair A B m x y) := by
    funext x y
    rw [mix]
    simp only [hab]
    exact resolve_pair β c m x y
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_kernel β n Z A B T).continuousOn
  have i₁ := (cube β n).law_probability (record_apart c).1 m
  have i₂ := (cube β n).law_probability (flat_disjoint c.left) m
  have i₃ := (cube β n).law_probability (flat_disjoint c.right) m
  have hε : 0 ≤ 9 * (rate β n * width k) :=
    mul_nonneg (by norm_num) (mul_nonneg (rate_nonneg β n) (width_nonneg k))
  have hw := wave_norm β c m
  have hbound := compressed (τ := (cube β n).law (flat Z) T m)
    (μ := (cube β n).law (flat Z) (flat A) m) (ν := (cube β n).law (flat Z) (flat B) m)
    (q := cell k A) (r := cell k B) (a := a) (b := b) (L := L) (V := V)
    (ε := 9 * (rate β n * width k))
    (G := amplitude (PinnedLaw (data (sample β n)) (cell k Z m)) (block k A) (block k B))
    (measurable_cell k A) (measurable_cell k B) (hf.comp (hb _)).measurable
    (hg.comp (hb _)).measurable (fun t x => (pf _).le) (fun t y => (pg _).le)
    (fun t x y => by
      rw [hab]
      exact (Real.le_norm_self _).trans (hL _ trivial))
    (by rw [hm]; exact hw) hε hV hR
    (fun i j => by
      rw [hm]
      have h := state_near β c hp i j
      refine ⟨?_,h.1⟩
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.2)
  simp only [hab,hm] at hbound
  exact hbound

theorem record (c : Cut n Z A B T) (hV : 0 < V) (hR : 4*(2*V) ≤ L) (k : ℕ) :
    average β n k Z A B L ≤ 2 * defect β n k ^ 2 + 2 * Real.exp (-V) +
      (2/V) * (cube β n).expect (above β n Z A B T V) := by
  let D := (cube β n).dens (flat Z)
  have cD : Continuous D := (cube β n).continuous_dens _
  have pD (m : Config) : 0 < D m := (cube β n).dens_pos _ _
  let K := 2 * defect β n k ^ 2 + 2 * Real.exp (-V)
  let R := fun m => K + (2/V) * tail β n Z A B T V m
  let S := fun p : UniqueCFT.Entropy.Pattern (block k Z) =>
    loss (reduction (PinnedLaw (data (sample β n)) p) (block k A) (block k B))
      (reduction_posSemidef _ _ _) L
  have hR' : (fun m => D m * R m) = fun m =>
      K * D m + (2/V) * (D m * tail β n Z A B T V m) := by
    funext m
    dsimp only [R]
    ring
  have c₂ : Continuous fun m => K * D m := continuous_const.mul cD
  have c₃ : Continuous fun m => (2/V) * (D m * tail β n Z A B T V m) :=
    continuous_const.mul (continuous_tail β c V)
  have cR : Continuous fun m => D m * R m := by
    rw [hR']
    exact c₂.add c₃
  have hb (p : UniqueCFT.Entropy.Pattern (block k Z)) :
      UniqueCFT.Entropy.weight (data (sample β n)) p * S p ≤
        ∫ m in cell k Z ⁻¹' {p}, D m * R m ∂haar := by
    have hw := weight_cell β c p
    by_cases hp : UniqueCFT.Entropy.weight (data (sample β n)) p = 0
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
    exact mul_le_mul_of_nonneg_left (branch β c hp hV hR) (pD m).le
  have h₁ : (∫ m, D m ∂haar) = 1 := (integral_mean _ (cube β n).continuous).trans (cube β n).one
  unfold average
  refine (Finset.sum_le_sum fun p _ => hb p).trans ?_
  rw [Equator.Prior.Amplitude.Schmidt.sum_cells (measurable_cell k Z) (integrable cR haar),hR',
    integral_add (integrable c₂ haar) (integrable c₃ haar),
    integral_const_mul,integral_const_mul,h₁,mul_one]
  have h₃ := average_tail β c V
  change (∫ m, D m * tail β n Z A B T V m ∂haar) = _ at h₃
  rw [h₃]

end

open Matrix Real

theorem count {n k : ℕ} {Z A B : Finset Sweep.Site} {L : ℝ}
    (hl : 2 * log ((2:ℝ) ^ (A.card * k)) ≤ L) :
    average β n k Z A B L ≤ exp (-(L/2)) := by
  have hs {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℝ) (h : ρ.PosSemidef)
      (hc : (Fintype.card ι : ℝ) = 2 ^ (A.card * k)) :
      loss ρ h L ≤ exp (-(L/2)) := by
    have hb : loss ρ h L ≤ ∑ _i : ι, exp (-L) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · exact hi.le
      exact (exp_pos _).le
    refine hb.trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,
      ← exp_log (show 0 < (2:ℝ) ^ (A.card*k) by positivity), ← exp_add]
    exact exp_le_exp.mpr (by linarith only [hl])
  unfold average
  refine (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
    (hs _ _ (card_pattern k A)) (weight_nonneg (data (sample β n)) z))).trans_eq ?_
  rw [← Finset.sum_mul,sum_weight,one_mul]

theorem fine (n N : ℕ) (p : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℝ, 1 ≤ L → L ≤ 2 * log ((2:ℝ) ^ (N*k)) →
      2 * defect β n k ^ 2 ≤ 1 / L^p := by
  obtain ⟨m, hm⟩ := exists_nat_gt p
  let r := 9 * (rate β n * (2 * π))
  let C := 2 * (N:ℝ) * log 2
  have hc : 0 ≤ C := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one m (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul (8 * r^2 * C^m)
  rw [mul_zero] at ht
  have hs := (Equator.Prior.Amplitude.Schmidt.half_limit r).abs
  rw [abs_zero] at hs
  filter_upwards [hs.eventually_le_const one_pos, ht.eventually_le_const one_pos] with k hk hk'
  intro L hL h
  have h0 := zero_lt_one.trans_le hL
  have h1 : L ≤ C * k := by
    rw [log_pow] at h
    push_cast at h
    unfold C
    linarith only [h]
  have h2 : L ^ p ≤ (C * k)^m := by
    refine (rpow_le_rpow_of_exponent_le hL hm.le).trans ?_
    rw [rpow_natCast]
    exact pow_le_pow_left₀ h0.le h1 m
  have he : defect β n k ^ 2 ≤ 4 * r^2 * (1/2:ℝ)^k := by
    rw [defect_eq]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_one_le hk) 2
    rw [sq_abs,mul_pow,sq_abs,mul_pow] at h3
    have h4 : ((1/2:ℝ)^k)^2 ≤ (1/2:ℝ)^k := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    change (exp (r * (1/2:ℝ)^k) - 1)^2 ≤ _
    linarith only [h3,mul_le_mul_of_nonneg_left h4 (sq_nonneg r)]
  rw [le_div_iff₀ (rpow_pos_of_pos h0 _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he zero_le_two) h2
    (rpow_nonneg h0.le _) (by positivity)).trans ?_
  rw [mul_pow]
  refine le_trans ?_ hk'
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Spectrum
end
