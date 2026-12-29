module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Branch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averages of the branch bounds over the measured angles

The bound for one branch holds at every angle in its cell. Integrate it
with the actual density of the measured angles. The averaged relative
entropy is the end-to-end information, and the averaged tail is an
expectation in the free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open UniqueCFT.Entropy
open Plane (layer data sample block)

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {m : Config} {V : ℝ}
  {F : Config → ℝ}

theorem continuous_average {F : Config × Config → ℝ} (hf : Continuous F) :
    Continuous fun σ => ∫ τ, F (σ,τ) ∂haar := continuous_parameter hf

theorem continuous_ends (A B : Finset Sweep.Site) (hf : Continuous F) :
    Continuous fun m => ∫ x, ∫ y, F (pair A B m x y) ∂haar ∂haar := by
  have h : Continuous fun ρ => ∫ y, F (blend (flat B) y ρ) ∂haar :=
    continuous_parameter (f := fun p : Config × Config => F (blend (flat B) p.2 p.1))
      (hf.comp ((continuous_blend _).comp continuous_swap))
  exact continuous_parameter (f := fun p : Config × Config =>
    ∫ y, F (blend (flat B) y (blend (flat A) p.2 p.1)) ∂haar)
      (h.comp ((continuous_blend _).comp continuous_swap))

theorem continuous_above (V : ℝ) : Continuous (above n Z A B T V) :=
  continuous_const.max (((continuous_kernel n Z A B T).log fun _ => (kernel_pos ..).ne').sub
    continuous_const)

section Record

variable (c : Cut n Z A B T)

include c

theorem price_eq (m : Config) : (cube n).dens (flat Z) m * price n Z A B m =
    ∫ x, ∫ y, (cube n).dens (flat (layer n)) (pair A B m x y) *
      (cube n).info (flat Z ∪ flat A) (flat Z ∪ flat B) (pair A B m x y) ∂haar ∂haar := by
  rw [price]
  simp only [log_wave c]
  rw [integral_wave c m ((cube n).info (flat Z ∪ flat A) (flat Z ∪ flat B)),
    mul_div_cancel₀ _ ((cube n).dens_pos _ _).ne']

theorem continuous_price : Continuous (price n Z A B) := by
  have h : price n Z A B = fun m => (∫ x, ∫ y, (cube n).dens (flat (layer n)) (pair A B m x y) *
      (cube n).info (flat Z ∪ flat A) (flat Z ∪ flat B) (pair A B m x y) ∂haar ∂haar) /
        (cube n).dens (flat Z) m := by
    funext m
    rw [← price_eq c,mul_div_cancel_left₀ _ ((cube n).dens_pos _ _).ne']
  rw [h]
  exact (continuous_ends A B (F := fun σ => (cube n).dens (flat (layer n)) σ *
    (cube n).info (flat Z ∪ flat A) (flat Z ∪ flat B) σ)
    (((cube n).continuous_dens _).mul ((cube n).continuous_info _ _))).div
      ((cube n).continuous_dens _) fun _ => ((cube n).dens_pos _ _).ne'

theorem average_price : (∫ m, (cube n).dens (flat Z) m * price n Z A B m ∂haar) =
    cmi (sample n) (flat Z) (flat A) (flat B) := by
  have hb := box_layer c
  have hz : flat Z ⊆ box n := (by grind : flat Z ⊆ flat Z ∪ flat A ∪ flat B).trans hb
  have ha : flat A ⊆ box n := (by grind : flat A ⊆ flat Z ∪ flat A ∪ flat B).trans hb
  have hb : flat B ⊆ box n := (by grind : flat B ⊆ flat Z ∪ flat A ∪ flat B).trans hb
  rw [cmi_eq hz ha hb (ends_disjoint c),← average_wave c ((cube n).continuous_info _ _)
    (info_depends _ (by rw [cover_flat c]; grind))]
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only
  rw [price]
  simp only [log_wave c]

theorem tail_eq (V : ℝ) (m : Config) : (cube n).dens (flat Z) m * tail n Z A B T V m =
    ∫ x, ∫ y, ∫ t, (cube n).dens (flat (layer n) ∪ T) (blend T t (pair A B m x y)) *
      above n Z A B T V (blend T t (pair A B m x y)) ∂haar ∂haar ∂haar := by
  rw [tail]
  simp only [Weight.integral_law,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h := slope_kernel c m x y t
  rw [eq_div_iff ((cube n).dens_pos (flat Z) m).ne'] at h
  dsimp only
  rw [← h]
  ring

theorem continuous_tail (V : ℝ) :
    Continuous fun m => (cube n).dens (flat Z) m * tail n Z A B T V m := by
  simp only [tail_eq c]
  let G := fun σ => (cube n).dens (flat (layer n) ∪ T) σ * above n Z A B T V σ
  have hg : Continuous G := ((cube n).continuous_dens _).mul (continuous_above V)
  exact continuous_ends A B (F := fun ρ => ∫ t, G (blend T t ρ) ∂haar)
    (continuous_parameter (f := fun p : Config × Config => G (blend T p.2 p.1))
      (hg.comp ((continuous_blend _).comp continuous_swap)))

theorem kernel_depends :
    DependsOn (kernel n Z A B T) ((flat (layer n) ∪ T : Finset Site) : Set Site) := by
  obtain ⟨f,g,_,_,_,_,df,dg,he⟩ := kernel_split c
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

theorem average_tail (V : ℝ) : (∫ m, (cube n).dens (flat Z) m * tail n Z A B T V m ∂haar) =
    (cube n).expect (above n Z A B T V) := by
  have h := average_kernel c (F := above n Z A B T V) (continuous_above V) fun σ τ h =>
    congrArg (fun r => max 0 (Real.log r - V)) (kernel_depends c h)
  exact h

/-- Average of the truncated price is at most the truncated information. -/
theorem average_min (d : ℝ) :
    (∫ m, (cube n).dens (flat Z) m * min 1 (price n Z A B m + d) ∂haar) ≤
      min 1 (cmi (sample n) (flat Z) (flat A) (flat B) + d) := by
  have hc := (cube n).continuous_dens (flat Z)
  have hp := continuous_price c
  have h₁ : (∫ m, (cube n).dens (flat Z) m ∂haar) = 1 :=
    (integral_mean _ (cube n).continuous).trans (cube n).one
  have hi := integrable (hc.mul (continuous_const.min (hp.add continuous_const))) haar
    (f := fun m => (cube n).dens (flat Z) m * min 1 (price n Z A B m + d))
  refine le_min ?_ ?_
  · exact (integral_mono hi (integrable hc haar) fun m =>
      mul_le_of_le_one_right ((cube n).dens_pos _ _).le (min_le_left _ _)).trans_eq h₁
  have h₂ : (∫ m, (cube n).dens (flat Z) m * price n Z A B m +
      (cube n).dens (flat Z) m * d ∂haar) =
        cmi (sample n) (flat Z) (flat A) (flat B) + d := by
    have i₁ : Integrable (fun m => (cube n).dens (flat Z) m * price n Z A B m) haar :=
      integrable (hc.mul hp) haar
    have i₂ : Integrable (fun m => (cube n).dens (flat Z) m * d) haar :=
      integrable (hc.mul continuous_const) haar
    rw [integral_add i₁ i₂,average_price c,integral_mul_const,h₁,one_mul]
  rw [← h₂]
  refine integral_mono hi (integrable ((hc.mul hp).add (hc.mul continuous_const)) haar) fun m => ?_
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ((cube n).dens_pos _ _).le).trans_eq
    (mul_add _ _ _)

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
