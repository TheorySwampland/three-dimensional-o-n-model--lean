module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Master
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rank estimate for a fixed digit record follows from
the positive product decomposition across a separating shell. Its
finite precision error vanishes before the volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Filter MeasureTheory
open Equator.Prior Equator.Prior.Volume
open Equator.Prior.Amplitude.Schmidt (mix)
open Equator.Plane (data sample block)
open StatisticalMechanics UniqueCFT.Entropy
open scoped Topology

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {m : Config} {V : ℝ}

def error (n k : ℕ) (A : Finset Sweep.Site) : ℝ :=
  4 * defect n k ^ 2 * Real.log (2 ^ (A.card * k))

theorem error_limit (n : ℕ) (A : Finset Sweep.Site) :
    Tendsto (fun k => error n k A) atTop (𝓝 0) := by
  simp only [error,defect_eq]
  exact Amplitude.Schmidt.defect_log _ _

def reference (n k : ℕ) (A B : Finset Sweep.Site) {Z : Finset Sweep.Site}
    (p : UniqueCFT.Entropy.Pattern (block k Z)) :
    Fin (Fintype.card (UniqueCFT.Entropy.Pattern (block k A))) → ℝ :=
  list (amplitude (PinnedLaw (data (sample n)) p) (block k A) (block k B))

def budget (n k : ℕ) (Z A B : Finset Sweep.Site) (T : Finset Site) (V : ℝ) (m : Config) : ℝ :=
  16 * Real.exp (-V) + error n k A + 16 * Equator.Prior.Volume.tail n Z A B T V m

theorem record (c : Cut n Z A B T)
    (hp : UniqueCFT.Entropy.weight (data (sample n)) (cell k Z m) ≠ 0) (hV : 0 ≤ V) :
    Reserve (reference n k A B (cell k Z m)) V (budget n k Z A B T V m) := by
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
  have hbound := compression (τ := (cube n).law (flat Z) T m)
    (μ := (cube n).law (flat Z) (flat A) m) (ν := (cube n).law (flat Z) (flat B) m)
    (q := cell k A) (r := cell k B) (a := a) (b := b) (L := L) (V := V)
    (ε := 9 * (rate n * width k))
    (G := amplitude (PinnedLaw (data (sample n)) (cell k Z m)) (block k A) (block k B))
    (measurable_cell k A) (measurable_cell k B) (hf.comp (hb _)).measurable
    (hg.comp (hb _)).measurable (fun t x => (pf _).le) (fun t y => (pg _).le)
    (fun t x y => by
      rw [hab]
      exact (Real.le_norm_self _).trans (hL _ trivial))
    (by rw [hm]; exact hw) (amplitude_norm _ _ _) hε hV
    (fun i j => by
      rw [hm]
      have h := state_near c hp i j
      refine ⟨?_,h.1⟩
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.2)
  simp only [hab,hm] at hbound
  rw [card_pattern] at hbound
  exact hbound

theorem integral_budget (c : Cut n Z A B T) (k : ℕ) (V : ℝ) :
    Continuous (fun m => (cube n).dens (flat Z) m * budget n k Z A B T V m) ∧
    (∫ m, (cube n).dens (flat Z) m * budget n k Z A B T V m ∂haar) =
      16 * Real.exp (-V) + error n k A + 16 * (cube n).expect (above n Z A B T V) := by
  let K := 16 * Real.exp (-V) + error n k A
  let D := (cube n).dens (flat Z)
  have h₁ : Continuous fun m => K * D m := continuous_const.mul ((cube n).continuous_dens _)
  have h₂ : Continuous fun m => 16 * (D m * Equator.Prior.Volume.tail n Z A B T V m) :=
    continuous_const.mul (continuous_tail c V)
  have he : (fun m => D m * budget n k Z A B T V m) =
      fun m => K * D m + 16 * (D m * Equator.Prior.Volume.tail n Z A B T V m) := by
    funext m
    change D m * (K + _) = _
    ring
  have hD : (∫ m, D m ∂haar) = 1 := (integral_mean _ (cube n).continuous).trans (cube n).one
  have ht := average_tail c V
  change (∫ m, D m * Equator.Prior.Volume.tail n Z A B T V m ∂haar) = _ at ht
  change Continuous (fun m => D m * budget n k Z A B T V m) ∧
    (∫ m, D m * budget n k Z A B T V m ∂haar) = _
  rw [he]
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add (integrable h₁ haar) (integrable h₂ haar),
    integral_const_mul,integral_const_mul,hD,mul_one,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
