module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entropy of one branch of the finite-temperature record.
Integrate the high part of the finite-temperature kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open Equator.Plane (layer data block)
open Equator.Prior.Amplitude.Schmidt (compress mix)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (glue_left glue_right amplitude_norm cell measurable_cell width
  width_nonneg Config blend continuous_blend pair flat_disjoint record_apart
  continuous_fill_left)

variable (β : ℝ)
variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {m : Config} {V : ℝ}
  {F : Config → ℝ}

/-- Relative entropy of the two ends at fixed measured angles. -/
def price (n : ℕ) (Z A B : Finset Sweep.Site) (m : Config) : ℝ :=
  ∫ x, ∫ y, wave β n Z A B (pair A B m x y) ^ 2 *
    Real.log (wave β n Z A B (pair A B m x y) ^ 2)
      ∂(cube β n).law (flat Z) (flat B) m ∂(cube β n).law (flat Z) (flat A) m

/-- Positive excess of the logarithm of the kernel over a level. -/
def above (n : ℕ) (Z A B : Finset Sweep.Site) (T : Finset Site) (V : ℝ) (σ : Config) : ℝ :=
  max 0 (Real.log (kernel β n Z A B T σ) - V)

/-- Conditional average of that excess at fixed measured angles. -/
def tail (n : ℕ) (Z A B : Finset Sweep.Site) (T : Finset Site) (V : ℝ) (m : Config) : ℝ :=
  ∫ x, ∫ y, ∫ t, wave β n Z A B (pair A B m x y) * kernel β n Z A B T (blend T t (pair A B m x y)) *
    above β n Z A B T V (blend T t (pair A B m x y)) ∂(cube β n).law (flat Z) T m
      ∂(cube β n).law (flat Z) (flat B) m ∂(cube β n).law (flat Z) (flat A) m

/-- Error factor β at digit depth `k`. -/
def defect (n k : ℕ) : ℝ := Real.exp (9 * (rate β n * width k)) - 1

section Record

variable (c : Cut n Z A B T)

include c

theorem branch (hp : UniqueCFT.Entropy.weight (data (sample β n)) (cell k Z m) ≠ 0) (hV : 0 ≤ V) :
    UniqueCFT.Entropy.entropy (reduction (PinnedLaw (data (sample β n)) (cell k Z m))
      (block k A) (block k B)) ≤
      9 * V * min 1 (price β n Z A B m + 2 * defect β n k) + 17 * Real.exp (-V) +
        4 * defect β n k ^ 2 * Real.log (Fintype.card (UniqueCFT.Entropy.Pattern (block k A))) +
          16 * tail β n Z A B T V m := by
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
  have hbound := Equator.Prior.Amplitude.Schmidt.bound_of_factor (τ := (cube β n).law (flat Z) T m)
    (μ := (cube β n).law (flat Z) (flat A) m) (ν := (cube β n).law (flat Z) (flat B) m)
    (q := cell k A) (r := cell k B) (a := a) (b := b) (L := L) (V := V)
    (ε := 9 * (rate β n * width k))
    (G := amplitude (PinnedLaw (data (sample β n)) (cell k Z m)) (block k A) (block k B))
    (measurable_cell k A) (measurable_cell k B) (hf.comp (hb _)).measurable
    (hg.comp (hb _)).measurable (fun t x => (pf _).le) (fun t y => (pg _).le)
    (fun t x y => by
      rw [hab]
      exact (Real.le_norm_self _).trans (hL _ trivial))
    (by rw [hm]; exact hw) (amplitude_norm _ _ _) hε hV
    (fun i j => by
      rw [hm]
      have h := state_near β c hp i j
      refine ⟨?_,h.1⟩
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.2)
  simp only [hab,hm] at hbound
  exact hbound

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open Equator.Plane (layer data block)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (Weight Config haar blend continuous_blend integrable
  continuous_parameter integral_mean info_depends pair cover_flat box_layer ends_disjoint
  continuous_ends)

variable (β : ℝ)
variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {m : Config} {V : ℝ}

theorem continuous_above (V : ℝ) : Continuous (above β n Z A B T V) :=
  continuous_const.max (((continuous_kernel β n Z A B T).log fun _ => (kernel_pos β ..).ne').sub
    continuous_const)

section Record

variable (c : Cut n Z A B T)

include c

theorem price_eq (m : Config) : (cube β n).dens (flat Z) m * price β n Z A B m =
    ∫ x, ∫ y, (cube β n).dens (flat (layer n)) (pair A B m x y) *
      (cube β n).info (flat Z ∪ flat A) (flat Z ∪ flat B) (pair A B m x y) ∂haar ∂haar := by
  rw [price]
  simp only [log_wave β c]
  rw [integral_wave β c m ((cube β n).info (flat Z ∪ flat A) (flat Z ∪ flat B)),
    mul_div_cancel₀ _ ((cube β n).dens_pos _ _).ne']

theorem continuous_price : Continuous (price β n Z A B) := by
  have h : price β n Z A B = fun m => (∫ x, ∫ y, (cube β n).dens (flat (layer n)) (pair A B m x y) *
      (cube β n).info (flat Z ∪ flat A) (flat Z ∪ flat B) (pair A B m x y) ∂haar ∂haar) /
        (cube β n).dens (flat Z) m := by
    funext m
    rw [← price_eq β c,mul_div_cancel_left₀ _ ((cube β n).dens_pos _ _).ne']
  rw [h]
  exact (continuous_ends A B (F := fun σ => (cube β n).dens (flat (layer n)) σ *
    (cube β n).info (flat Z ∪ flat A) (flat Z ∪ flat B) σ)
    (((cube β n).continuous_dens _).mul ((cube β n).continuous_info _ _))).div
      ((cube β n).continuous_dens _) fun _ => ((cube β n).dens_pos _ _).ne'

theorem average_price : (∫ m, (cube β n).dens (flat Z) m * price β n Z A B m ∂haar) =
    Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B) := by
  have hb := box_layer c
  have hz : flat Z ⊆ box n := (by grind : flat Z ⊆ flat Z ∪ flat A ∪ flat B).trans hb
  have ha : flat A ⊆ box n := (by grind : flat A ⊆ flat Z ∪ flat A ∪ flat B).trans hb
  have hb : flat B ⊆ box n := (by grind : flat B ⊆ flat Z ∪ flat A ∪ flat B).trans hb
  rw [cmi_eq β hz ha hb (ends_disjoint c),← average_wave β c ((cube β n).continuous_info _ _)
    (info_depends _ (by rw [cover_flat c]; grind))]
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only
  rw [price]
  simp only [log_wave β c]

theorem tail_eq (V : ℝ) (m : Config) : (cube β n).dens (flat Z) m * tail β n Z A B T V m =
    ∫ x, ∫ y, ∫ t, (cube β n).dens (flat (layer n) ∪ T) (blend T t (pair A B m x y)) *
      above β n Z A B T V (blend T t (pair A B m x y)) ∂haar ∂haar ∂haar := by
  rw [tail]
  simp only [Weight.integral_law,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h := slope_kernel β c m x y t
  rw [eq_div_iff ((cube β n).dens_pos (flat Z) m).ne'] at h
  dsimp only
  rw [← h]
  ring

theorem continuous_tail (V : ℝ) :
    Continuous fun m => (cube β n).dens (flat Z) m * tail β n Z A B T V m := by
  simp only [tail_eq β c]
  let G := fun σ => (cube β n).dens (flat (layer n) ∪ T) σ * above β n Z A B T V σ
  have hg : Continuous G := ((cube β n).continuous_dens _).mul (continuous_above β V)
  exact continuous_ends A B (F := fun ρ => ∫ t, G (blend T t ρ) ∂haar)
    (continuous_parameter (f := fun p : Config × Config => G (blend T p.2 p.1))
      (hg.comp ((continuous_blend _).comp continuous_swap)))

theorem kernel_depends :
    DependsOn (kernel β n Z A B T) ((flat (layer n) ∪ T : Finset Site) : Set Site) := by
  obtain ⟨f,g,_,_,_,_,df,dg,he⟩ := kernel_split β c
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

theorem average_tail (V : ℝ) : (∫ m, (cube β n).dens (flat Z) m * tail β n Z A B T V m ∂haar) =
    (cube β n).expect (above β n Z A B T V) := by
  have h := average_kernel β c (F := above β n Z A B T V) (continuous_above β V) fun σ τ h =>
    congrArg (fun r => max 0 (Real.log r - V)) (kernel_depends β c h)
  exact h

/-- Average of the truncated price is at most the truncated information. -/
theorem average_min (d : ℝ) :
    (∫ m, (cube β n).dens (flat Z) m * min 1 (price β n Z A B m + d) ∂haar) ≤
      min 1 (Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B) + d) := by
  have hc := (cube β n).continuous_dens (flat Z)
  have hp := continuous_price β c
  have h₁ : (∫ m, (cube β n).dens (flat Z) m ∂haar) = 1 :=
    (integral_mean _ (cube β n).continuous).trans (cube β n).one
  have hi := integrable (hc.mul (continuous_const.min (hp.add continuous_const))) haar
    (f := fun m => (cube β n).dens (flat Z) m * min 1 (price β n Z A B m + d))
  refine le_min ?_ ?_
  · exact (integral_mono hi (integrable hc haar) fun m =>
      mul_le_of_le_one_right ((cube β n).dens_pos _ _).le (min_le_left _ _)).trans_eq h₁
  have h₂ : (∫ m, (cube β n).dens (flat Z) m * price β n Z A B m +
      (cube β n).dens (flat Z) m * d ∂haar) =
        Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B) + d := by
    have i₁ : Integrable (fun m => (cube β n).dens (flat Z) m * price β n Z A B m) haar :=
      integrable (hc.mul hp) haar
    have i₂ : Integrable (fun m => (cube β n).dens (flat Z) m * d) haar :=
      integrable (hc.mul continuous_const) haar
    rw [integral_add i₁ i₂,average_price β c,integral_mul_const,h₁,one_mul]
  rw [← h₂]
  refine integral_mono hi (integrable ((hc.mul hp).add (hc.mul continuous_const)) haar) fun m => ?_
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ((cube β n).dens_pos _ _).le).trans_eq
    (mul_add _ _ _)

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end
