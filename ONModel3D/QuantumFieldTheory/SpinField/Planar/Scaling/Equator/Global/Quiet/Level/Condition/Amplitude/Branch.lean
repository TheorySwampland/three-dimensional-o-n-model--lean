module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Stage
import Mathlib.Tactic.Ring

/-! Apply the Schmidt estimate on every digit branch. Its two error
terms are angle information and a level tail for the positive product
kernel. Both averages are taken with respect to the actual field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude

open Filter MeasureTheory UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Prior.Volume (Config Weight blend continuous_blend continuous_fill_left
  record_apart flat_disjoint cover_flat pair cell width width_nonneg measurable_cell glue_left
  glue_right amplitude_norm continuous_ends haar ends_disjoint info_depends continuous_parameter
  integral_mean integrable)
open Equator.Plane (data block)
open Equator.Prior.Amplitude.Schmidt (mix)
open scoped Topology

variable {n : ℕ} (u : Mirror n) {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ}

variable {k : ℕ} {m : Config} {V : ℝ}

/-- Relative entropy of the two ends at fixed measured angles. -/
def price (Z A B : Finset Sweep.Site) (m : Config) : ℝ :=
  ∫ x, ∫ y, wave u Z A B (pair A B m x y) ^ 2 *
    Real.log (wave u Z A B (pair A B m x y) ^ 2)
      ∂u.law.law (flat Z) (flat B) m ∂u.law.law (flat Z) (flat A) m

/-- Positive excess of the logarithm of the kernel over a level. -/
def above (Z A B : Finset Sweep.Site) (T : Finset Site) (V : ℝ) (σ : Config) : ℝ :=
  max 0 (Real.log (kernel u Z A B T σ) - V)

/-- Conditional average of that excess at fixed measured angles. -/
def tail (Z A B : Finset Sweep.Site) (T : Finset Site) (V : ℝ) (m : Config) : ℝ :=
  ∫ x, ∫ y, ∫ t, wave u Z A B (pair A B m x y) * kernel u Z A B T (blend T t (pair A B m x y)) *
    above u Z A B T V (blend T t (pair A B m x y)) ∂u.law.law (flat Z) T m
      ∂u.law.law (flat Z) (flat B) m ∂u.law.law (flat Z) (flat A) m

/-- Error factor at digit depth `k`. -/
def defect (k : ℕ) : ℝ := Real.exp (9 * (rate u * width k)) - 1

section Record

variable (c : Equator.Prior.Cut n Z A B T)

include c

theorem branch (hp : UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) (cell k Z m) ≠ 0) (hV : 0 ≤ V) :
    UniqueCFT.Entropy.entropy (reduction (PinnedLaw (data (Turn.ensemble u.law)) (cell k Z m))
      (block k A) (block k B)) ≤
      9 * V * min 1 (price u Z A B m + 2 * defect u k) + 17 * Real.exp (-V) +
        4 * defect u k ^ 2 * Real.log (Fintype.card (UniqueCFT.Entropy.Pattern (block k A))) +
          16 * tail u Z A B T V m := by
  obtain ⟨f,g,hf,hg,pf,pg,df,dg,he⟩ := kernel_split u c
  let a : Config → Config → ℝ := fun t x => f (blend (flat A) x (blend T t m))
  let b : Config → Config → ℝ := fun t y => g (blend (flat B) y (blend T t m))
  have hb (S : Finset Site) : Continuous fun p : Config × Config => blend S p.2 (blend T p.1 m) :=
    (continuous_blend S).comp (continuous_snd.prodMk ((continuous_fill_left T m).comp continuous_fst))
  have hab (t x y : Config) : a t x * b t y = kernel u Z A B T (blend T t (pair A B m x y)) := by
    change f _ * g _ = _
    rw [glue_left c df m x y t,glue_right c dg m x y t,he]
  have hm : mix (u.law.law (flat Z) T m) a b = fun x y => wave u Z A B (pair A B m x y) := by
    funext x y
    rw [mix]
    simp only [hab]
    exact resolve_pair u c m x y
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_kernel u Z A B T).continuousOn
  have i₁ := u.law.law_probability (record_apart c).1 m
  have i₂ := u.law.law_probability (flat_disjoint c.left) m
  have i₃ := u.law.law_probability (flat_disjoint c.right) m
  have hε : 0 ≤ 9 * (rate u * width k) :=
    mul_nonneg (by norm_num) (mul_nonneg (rate_nonneg u) (width_nonneg k))
  have hw := wave_norm u c m
  have hbound := Equator.Prior.Amplitude.Schmidt.bound_of_factor (τ := u.law.law (flat Z) T m)
    (μ := u.law.law (flat Z) (flat A) m) (ν := u.law.law (flat Z) (flat B) m)
    (q := cell k A) (r := cell k B) (a := a) (b := b) (L := L) (V := V)
    (ε := 9 * (rate u * width k))
    (G := amplitude (PinnedLaw (data (Turn.ensemble u.law)) (cell k Z m)) (block k A) (block k B))
    (measurable_cell k A) (measurable_cell k B) (hf.comp (hb _)).measurable
    (hg.comp (hb _)).measurable (fun t x => (pf _).le) (fun t y => (pg _).le)
    (fun t x y => by
      rw [hab]
      exact (Real.le_norm_self _).trans (hL _ trivial))
    (by rw [hm]; exact hw) (amplitude_norm _ _ _) hε hV
    (fun i j => by
      rw [hm]
      have h := state_near u c hp i j
      refine ⟨?_,h.1⟩
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.2)
  simp only [hab,hm] at hbound
  exact hbound

end Record

theorem continuous_above (V : ℝ) : Continuous (above u Z A B T V) :=
  continuous_const.max (((continuous_kernel u Z A B T).log fun _ => (kernel_pos ..).ne').sub
    continuous_const)

section Record

variable (c : Equator.Prior.Cut n Z A B T)

include c

theorem price_eq (m : Config) : u.law.dens (flat Z) m * price u Z A B m =
    ∫ x, ∫ y, u.law.dens (flat (layer n)) (pair A B m x y) *
      u.law.info (flat Z ∪ flat A) (flat Z ∪ flat B) (pair A B m x y) ∂haar ∂haar := by
  rw [price]
  simp only [log_wave u c]
  rw [integral_wave u c m (u.law.info (flat Z ∪ flat A) (flat Z ∪ flat B)),
    mul_div_cancel₀ _ (u.law.dens_pos _ _).ne']

theorem continuous_price : Continuous (price u Z A B) := by
  have h : price u Z A B = fun m => (∫ x, ∫ y, u.law.dens (flat (layer n)) (pair A B m x y) *
      u.law.info (flat Z ∪ flat A) (flat Z ∪ flat B) (pair A B m x y) ∂haar ∂haar) /
        u.law.dens (flat Z) m := by
    funext m
    rw [← price_eq u c,mul_div_cancel_left₀ _ (u.law.dens_pos _ _).ne']
  rw [h]
  exact (continuous_ends A B (F := fun σ => u.law.dens (flat (layer n)) σ *
    u.law.info (flat Z ∪ flat A) (flat Z ∪ flat B) σ)
    ((u.law.continuous_dens _).mul (u.law.continuous_info _ _))).div
      (u.law.continuous_dens _) fun _ => (u.law.dens_pos _ _).ne'

theorem average_price : (∫ m, u.law.dens (flat Z) m * price u Z A B m ∂haar) =
    Equator.Prior.cmi (Turn.ensemble u.law) (flat Z) (flat A) (flat B) := by
  rw [Cut.info_eq _ _ (ends_disjoint c),← average_wave u c (u.law.continuous_info _ _)
    (info_depends _ (by rw [cover_flat c]; grind))]
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only
  rw [price]
  simp only [log_wave u c]

theorem tail_eq (V : ℝ) (m : Config) : u.law.dens (flat Z) m * tail u Z A B T V m =
    ∫ x, ∫ y, ∫ t, u.law.dens (flat (layer n) ∪ T) (blend T t (pair A B m x y)) *
      above u Z A B T V (blend T t (pair A B m x y)) ∂haar ∂haar ∂haar := by
  rw [tail]
  simp only [Weight.integral_law,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h := slope_kernel u c m x y t
  rw [eq_div_iff (u.law.dens_pos (flat Z) m).ne'] at h
  dsimp only
  rw [← h]
  ring

theorem continuous_tail (V : ℝ) :
    Continuous fun m => u.law.dens (flat Z) m * tail u Z A B T V m := by
  simp only [tail_eq u c]
  let G := fun σ => u.law.dens (flat (layer n) ∪ T) σ * above u Z A B T V σ
  have hg : Continuous G := (u.law.continuous_dens _).mul (continuous_above u V)
  exact continuous_ends A B (F := fun ρ => ∫ t, G (blend T t ρ) ∂haar)
    (continuous_parameter (f := fun p : Config × Config => G (blend T p.2 p.1))
      (hg.comp ((continuous_blend _).comp continuous_swap)))

theorem kernel_depends :
    DependsOn (kernel u Z A B T) ((flat (layer n) ∪ T : Finset Site) : Set Site) := by
  obtain ⟨f,g,_,_,_,_,df,dg,he⟩ := kernel_split u c
  intro σ τ h
  have hl := cover_flat c
  rw [he,he,df fun x hx => h x (by
    have : x ∈ flat Z ∪ flat A ∪ T := hx
    change x ∈ flat (layer n) ∪ T
    rw [hl]
    grind),dg fun x hx => h x (by
    have : x ∈ flat Z ∪ flat B ∪ T := hx
    change x ∈ flat (layer n) ∪ T
    rw [hl]
    grind)]

theorem average_tail (V : ℝ) : (∫ m, u.law.dens (flat Z) m * tail u Z A B T V m ∂haar) =
    u.law.expect (above u Z A B T V) := by
  have h := average_kernel u c (F := above u Z A B T V) (continuous_above u V) fun σ τ h =>
    congrArg (fun r => max 0 (Real.log r - V)) (kernel_depends u c h)
  exact h

/-- Average of the truncated price is at most the truncated information. -/
theorem average_min (d : ℝ) :
    (∫ m, u.law.dens (flat Z) m * min 1 (price u Z A B m + d) ∂haar) ≤
      min 1 (Equator.Prior.cmi (Turn.ensemble u.law) (flat Z) (flat A) (flat B) + d) := by
  have hc := u.law.continuous_dens (flat Z)
  have hp := continuous_price u c
  have h₁ : (∫ m, u.law.dens (flat Z) m ∂haar) = 1 :=
    (integral_mean _ u.law.continuous).trans u.law.one
  have hi := integrable (hc.mul (continuous_const.min (hp.add continuous_const))) haar
    (f := fun m => u.law.dens (flat Z) m * min 1 (price u Z A B m + d))
  refine le_min ?_ ?_
  · exact (integral_mono hi (integrable hc haar) fun m =>
      mul_le_of_le_one_right (u.law.dens_pos _ _).le (min_le_left _ _)).trans_eq h₁
  have h₂ : (∫ m, u.law.dens (flat Z) m * price u Z A B m +
      u.law.dens (flat Z) m * d ∂haar) =
        Equator.Prior.cmi (Turn.ensemble u.law) (flat Z) (flat A) (flat B) + d := by
    have i₁ : Integrable (fun m => u.law.dens (flat Z) m * price u Z A B m) haar :=
      integrable (hc.mul hp) haar
    have i₂ : Integrable (fun m => u.law.dens (flat Z) m * d) haar :=
      integrable (hc.mul continuous_const) haar
    rw [integral_add i₁ i₂,average_price u c,integral_mul_const,h₁,one_mul]
  rw [← h₂]
  refine integral_mono hi (integrable ((hc.mul hp).add (hc.mul continuous_const)) haar) fun m => ?_
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (u.law.dens_pos _ _).le).trans_eq
    (mul_add _ _ _)

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude
end
