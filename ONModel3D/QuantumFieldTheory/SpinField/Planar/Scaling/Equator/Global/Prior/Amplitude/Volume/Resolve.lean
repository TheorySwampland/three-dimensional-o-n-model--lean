module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The record averages its products to the wave function

Average the products with the conditional law of the separating record.
The result is the conditional wave function. After multiplying by the
wave function, the joint average is the law of the plane and the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open UniqueCFT.Entropy
open Plane (layer place)

variable {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ} {σ τ ρ : Config}

theorem mean_amp {S R : Finset Site} (h : S ⊆ R) (σ : Config) :
    mean S (amp n R) σ = amp n S σ := by
  rw [amp,← mean_mean (f := upper n) (continuous_part (inner n)) h]
  exact integral_div _ _

section Record

variable (c : Cut n Z A B T)

include c

theorem scale_off (t ρ : Config) : scale n Z A B (blend T t ρ) = scale n Z A B ρ :=
  blend_off (scale_depends n Z A B) fun _ hx =>
    Finset.disjoint_left.mp (record_disjoint c) ((cover_flat c) ▸ hx)

theorem dens_off (t ρ : Config) : (cube n).dens (flat Z) (blend T t ρ) = (cube n).dens (flat Z) ρ :=
  blend_off ((cube n).dens_depends _) fun _ hx => Finset.disjoint_left.mp (record_apart c).1 hx

theorem resolve (ρ : Config) :
    (∫ t, kernel n Z A B T (blend T t ρ) ∂(cube n).law (flat Z) T ρ) = wave n Z A B ρ := by
  have hd : DependsOn (amp n (flat (layer n) ∪ T)) ((flat (layer n) ∪ T : Finset Site) : Set Site) :=
    fun σ τ h => congrArg (· / _) (mean_depends' _ _ h)
  rw [Weight.integral_law]
  have h (t : Config) : (cube n).slope (flat Z) T ρ t * kernel n Z A B T (blend T t ρ) =
      amp n (flat (layer n) ∪ T) (blend T t ρ) * scale n Z A B ρ := by
    have h₁ := ((cube n).dens_pos (flat Z) ρ).ne'
    have h₂ := ((cube n).dens_pos (flat Z ∪ T) (blend T t ρ)).ne'
    rw [Weight.slope,kernel,scale_off c,dens_off c]
    field_simp
  simp only [h]
  rw [integral_mul_const,integral_fiber (record_disjoint c) hd,mean_amp Finset.subset_union_left]
  rfl

theorem resolve_pair (m x y : Config) :
    (∫ t, kernel n Z A B T (blend T t (pair A B m x y)) ∂(cube n).law (flat Z) T m) =
      wave n Z A B (pair A B m x y) := by
  rw [← resolve c,(cube n).law_congr T (pair_record c m x y)]

omit c in
theorem integral_glue (hf : Continuous F) :
    (∫ m, ∫ x, ∫ y, ∫ t, F (blend T t (pair A B m x y)) ∂haar ∂haar ∂haar ∂haar) =
      ∫ σ, F σ ∂haar := by
  have hc : Continuous fun ρ => ∫ t, F (blend T t ρ) ∂haar :=
    continuous_parameter (f := fun p : Config × Config => F (blend T p.2 p.1))
      (hf.comp ((continuous_blend _).comp continuous_swap))
  exact (integral_pair A B hc).trans (integral_out T hf)

theorem slope_record (m x y t : Config) : (cube n).slope (flat Z) T m t =
    (cube n).dens (flat Z ∪ T) (blend T t (pair A B m x y)) / (cube n).dens (flat Z) m := by
  rw [← (cube n).slope_congr T (pair_record c m x y),Weight.slope,
    (cube n).dens_depends (flat Z) (pair_record c m x y)]

theorem slope_kernel (m x y t : Config) :
    (cube n).slope (flat Z) (flat A) m x * ((cube n).slope (flat Z) (flat B) m y *
      ((cube n).slope (flat Z) T m t * (wave n Z A B (pair A B m x y) *
        kernel n Z A B T (blend T t (pair A B m x y))))) =
      (cube n).dens (flat (layer n) ∪ T) (blend T t (pair A B m x y)) /
        (cube n).dens (flat Z) m := by
  let ρ := pair A B m x y
  have hz : (cube n).dens (flat Z) m = (cube n).dens (flat Z) ρ :=
    ((cube n).dens_depends (flat Z) (pair_record c m x y)).symm
  have hs := scale_sq n Z A B ρ
  have ht : (cube n).dens (flat (layer n) ∪ T) (blend T t ρ) =
      amp n (flat (layer n) ∪ T) (blend T t ρ) * amp n (flat (layer n)) ρ := by
    rw [dens_amp Finset.subset_union_left (fun x hx => ?_)]
    · refine congrArg (_ * ·) (blend_off (F := amp n (flat (layer n)))
        (fun σ τ h => congrArg (· / _) (mean_depends' _ _ h)) fun x hx =>
          Finset.disjoint_left.mp (record_disjoint c) hx)
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (mem_layer.mp hx).2.ge
    exact (c.positive x hx).le
  have h₁ := ((cube n).dens_pos (flat Z) ρ).ne'
  have h₂ := ((cube n).dens_pos (flat Z ∪ flat A) ρ).ne'
  have h₃ := ((cube n).dens_pos (flat Z ∪ flat B) ρ).ne'
  have h₄ := ((cube n).dens_pos (flat Z ∪ T) (blend T t ρ)).ne'
  rw [slope_left c m x y,slope_right c m x y,slope_record c m x y,hz]
  change _ = (cube n).dens (flat (layer n) ∪ T) (blend T t ρ) / _
  rw [ht,wave,kernel,scale_off c,dens_off c]
  change (cube n).dens (flat Z ∪ flat A) ρ / (cube n).dens (flat Z) ρ *
    ((cube n).dens (flat Z ∪ flat B) ρ / (cube n).dens (flat Z) ρ *
      ((cube n).dens (flat Z ∪ T) (blend T t ρ) / (cube n).dens (flat Z) ρ *
        (amp n (flat (layer n)) ρ * scale n Z A B ρ *
          (amp n (flat (layer n) ∪ T) (blend T t ρ) * scale n Z A B ρ *
            ((cube n).dens (flat Z) ρ / (cube n).dens (flat Z ∪ T) (blend T t ρ)))))) = _
  calc
    _ = (cube n).dens (flat Z ∪ flat A) ρ * (cube n).dens (flat Z ∪ flat B) ρ /
        (cube n).dens (flat Z) ρ ^ 2 * scale n Z A B ρ ^ 2 *
          (amp n (flat (layer n)) ρ * amp n (flat (layer n) ∪ T) (blend T t ρ)) := by
      field_simp
    _ = _ := by
      rw [hs]
      field_simp

/-- Average of an observation of the plane and the record. -/
theorem average_kernel (hf : Continuous F)
    (hd : DependsOn F ((flat (layer n) ∪ T : Finset Site) : Set Site)) :
    (∫ m, (cube n).dens (flat Z) m * (∫ x, ∫ y, ∫ t, wave n Z A B (pair A B m x y) *
      kernel n Z A B T (blend T t (pair A B m x y)) * F (blend T t (pair A B m x y))
        ∂(cube n).law (flat Z) T m ∂(cube n).law (flat Z) (flat B) m
          ∂(cube n).law (flat Z) (flat A) m) ∂haar) = (cube n).expect F := by
  rw [(cube n).expect_mean hf hd]
  refine Eq.trans ?_ ((integral_glue (A := A) (B := B) (T := T) (((cube n).continuous_dens (flat (layer n) ∪ T)).mul hf)).trans
    (integral_congr_ae (.of_forall fun σ => mul_comm _ _)))
  refine integral_congr_ae (.of_forall fun m => ?_)
  simp only [Weight.integral_law,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h := slope_kernel c m x y t
  have hz := ((cube n).dens_pos (flat Z) m).ne'
  rw [eq_div_iff hz] at h
  change _ = (cube n).dens (flat (layer n) ∪ T) (blend T t (pair A B m x y)) *
    F (blend T t (pair A B m x y))
  rw [← h]
  ring

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
