module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Resolve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integrate the row wave in either or both ends.
The row wave as a positive mixture indexed by the upper record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (Weight Config haar blend blend_of_notMem pair integral_pair
  pair_record flat_disjoint cover_flat blend_comm integral_fiber)

variable (β : ℝ)
variable {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ} {σ τ ρ : Config}

section Record

variable (c : Cut n Z A B T)

include c

theorem slope_left (m x y : Config) : (cube β n).slope (flat Z) (flat A) m x =
    (cube β n).dens (flat Z ∪ flat A) (pair A B m x y) / (cube β n).dens (flat Z) (pair A B m x y) := by
  rw [Weight.slope,(cube β n).dens_depends (flat Z) (pair_record c m x y)]
  refine congrArg (· / _) ((cube β n).dens_depends _ fun i hi => ?_)
  refine (blend_of_notMem ?_).symm
  have h₁ := Finset.disjoint_left.mp (flat_disjoint c.right)
  have h₂ := Finset.disjoint_left.mp (flat_disjoint c.apart)
  exact (Finset.mem_union.mp hi).elim (fun h => h₁ h) (fun h => h₂ h)

theorem slope_right (m x y : Config) : (cube β n).slope (flat Z) (flat B) m y =
    (cube β n).dens (flat Z ∪ flat B) (pair A B m x y) / (cube β n).dens (flat Z) (pair A B m x y) := by
  rw [Weight.slope,(cube β n).dens_depends (flat Z) (pair_record c m x y)]
  refine congrArg (· / _) ((cube β n).dens_depends _ fun i hi => ?_)
  rw [pair,← blend_comm (flat_disjoint c.apart)]
  refine (blend_of_notMem ?_).symm
  have h₁ := Finset.disjoint_left.mp (flat_disjoint c.left)
  have h₂ := Finset.disjoint_right.mp (flat_disjoint c.apart)
  exact (Finset.mem_union.mp hi).elim (fun h => h₁ h) (fun h => h₂ h)

/-- At the glued configuration the conditional weights multiply to the
density of the plane divided by that of the record. -/
theorem slope_wave (m x y : Config) :
    (cube β n).slope (flat Z) (flat A) m x * ((cube β n).slope (flat Z) (flat B) m y *
      wave β n Z A B (pair A B m x y) ^ 2) =
      (cube β n).dens (flat (layer n)) (pair A B m x y) / (cube β n).dens (flat Z) m := by
  have hd := fun S => ((cube β n).dens_pos S (pair A B m x y)).ne'
  rw [slope_left β c m x y,slope_right β c m x y,wave_sq β,
    ← (cube β n).dens_depends (flat Z) (pair_record c m x y)]
  have h₁ := hd (flat Z)
  have h₂ := hd (flat Z ∪ flat A)
  have h₃ := hd (flat Z ∪ flat B)
  field_simp

theorem integral_wave (m : Config) (F : Config → ℝ) :
    (∫ x, ∫ y, wave β n Z A B (pair A B m x y) ^ 2 * F (pair A B m x y)
      ∂(cube β n).law (flat Z) (flat B) m ∂(cube β n).law (flat Z) (flat A) m) =
      (∫ x, ∫ y, (cube β n).dens (flat (layer n)) (pair A B m x y) * F (pair A B m x y)
        ∂haar ∂haar) / (cube β n).dens (flat Z) m := by
  simp only [Weight.integral_law,← integral_const_mul]
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← mul_assoc ((cube β n).slope _ _ _ y),← mul_assoc,slope_wave β c]
  ring

theorem wave_norm (m : Config) :
    (∫ x, ∫ y, wave β n Z A B (pair A B m x y) ^ 2
      ∂(cube β n).law (flat Z) (flat B) m ∂(cube β n).law (flat Z) (flat A) m) = 1 := by
  have h := integral_wave β c m fun _ => 1
  simp only [mul_one] at h
  rw [h,div_eq_one_iff_eq ((cube β n).dens_pos _ _).ne']
  have hj : Disjoint (flat Z ∪ flat A) (flat B) :=
    Finset.disjoint_union_left.mpr ⟨flat_disjoint c.right,flat_disjoint c.apart⟩
  have hy (x : Config) : (∫ y, (cube β n).dens (flat (layer n)) (pair A B m x y) ∂haar) =
      (cube β n).dens (flat Z ∪ flat A) (blend (flat A) x m) := by
    rw [← (cube β n).mean_dens (S := flat Z ∪ flat A) (T := flat (layer n))
      ((cover_flat c) ▸ Finset.subset_union_left)]
    exact integral_fiber hj ((cover_flat c) ▸ (cube β n).dens_depends _) _
  simp only [hy]
  rw [integral_fiber (flat_disjoint c.left) ((cube β n).dens_depends _),
    (cube β n).mean_dens Finset.subset_union_left]

/-- Average of an observation of the plane, taken first in the conditional state. -/
theorem average_wave (hf : Continuous F) (hd : DependsOn F (flat (layer n) : Set Site)) :
    (∫ m, (cube β n).dens (flat Z) m * (∫ x, ∫ y, wave β n Z A B (pair A B m x y) ^ 2 *
      F (pair A B m x y) ∂(cube β n).law (flat Z) (flat B) m ∂(cube β n).law (flat Z) (flat A) m) ∂haar) =
      (cube β n).expect F := by
  rw [(cube β n).expect_mean hf hd]
  refine Eq.trans ?_ ((integral_pair A B (((cube β n).continuous_dens (flat (layer n))).mul hf)).trans
    (integral_congr_ae (.of_forall fun σ => mul_comm _ _)))
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only
  rw [integral_wave β c,mul_div_cancel₀ _ ((cube β n).dens_pos _ _).ne']
  rfl

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (Weight Config haar blend mean mean_mean mean_depends' inner pair
  pair_record mem_layer cover_flat record_disjoint record_apart blend_off integral_fiber
  integral_glue)

variable (β : ℝ)
variable {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ} {σ τ ρ : Config}

theorem mean_amp {S R : Finset Site} (h : S ⊆ R) (σ : Config) :
    mean S (amp β n R) σ = amp β n S σ := by
  rw [amp,← mean_mean (f := upper β n) (continuous_part β (inner n)) h]
  exact integral_div _ _

section Record

variable (c : Cut n Z A B T)

include c

theorem scale_off (t ρ : Config) : scale β n Z A B (blend T t ρ) = scale β n Z A B ρ :=
  blend_off (scale_depends β n Z A B) fun _ hx =>
    Finset.disjoint_left.mp (record_disjoint c) ((cover_flat c) ▸ hx)

theorem dens_off (t ρ : Config) : (cube β n).dens (flat Z) (blend T t ρ) = (cube β n).dens (flat Z) ρ :=
  blend_off ((cube β n).dens_depends _) fun _ hx => Finset.disjoint_left.mp (record_apart c).1 hx

theorem resolve (ρ : Config) :
    (∫ t, kernel β n Z A B T (blend T t ρ) ∂(cube β n).law (flat Z) T ρ) = wave β n Z A B ρ := by
  have hd : DependsOn (amp β n (flat (layer n) ∪ T)) ((flat (layer n) ∪ T : Finset Site) : Set Site) :=
    fun σ τ h => congrArg (· / _) (mean_depends' _ _ h)
  rw [Weight.integral_law]
  have h (t : Config) : (cube β n).slope (flat Z) T ρ t * kernel β n Z A B T (blend T t ρ) =
      amp β n (flat (layer n) ∪ T) (blend T t ρ) * scale β n Z A B ρ := by
    have h₁ := ((cube β n).dens_pos (flat Z) ρ).ne'
    have h₂ := ((cube β n).dens_pos (flat Z ∪ T) (blend T t ρ)).ne'
    rw [Weight.slope,kernel,scale_off β c,dens_off β c]
    field_simp
  simp only [h]
  rw [integral_mul_const,integral_fiber (record_disjoint c) hd,mean_amp β Finset.subset_union_left]
  rfl

theorem resolve_pair (m x y : Config) :
    (∫ t, kernel β n Z A B T (blend T t (pair A B m x y)) ∂(cube β n).law (flat Z) T m) =
      wave β n Z A B (pair A B m x y) := by
  rw [← resolve β c,(cube β n).law_congr T (pair_record c m x y)]

theorem slope_record (m x y t : Config) : (cube β n).slope (flat Z) T m t =
    (cube β n).dens (flat Z ∪ T) (blend T t (pair A B m x y)) / (cube β n).dens (flat Z) m := by
  rw [← (cube β n).slope_congr T (pair_record c m x y),Weight.slope,
    (cube β n).dens_depends (flat Z) (pair_record c m x y)]

theorem slope_kernel (m x y t : Config) :
    (cube β n).slope (flat Z) (flat A) m x * ((cube β n).slope (flat Z) (flat B) m y *
      ((cube β n).slope (flat Z) T m t * (wave β n Z A B (pair A B m x y) *
        kernel β n Z A B T (blend T t (pair A B m x y))))) =
      (cube β n).dens (flat (layer n) ∪ T) (blend T t (pair A B m x y)) /
        (cube β n).dens (flat Z) m := by
  let ρ := pair A B m x y
  have hz : (cube β n).dens (flat Z) m = (cube β n).dens (flat Z) ρ :=
    ((cube β n).dens_depends (flat Z) (pair_record c m x y)).symm
  have hs := scale_sq β n Z A B ρ
  have ht : (cube β n).dens (flat (layer n) ∪ T) (blend T t ρ) =
      amp β n (flat (layer n) ∪ T) (blend T t ρ) * amp β n (flat (layer n)) ρ := by
    rw [dens_amp β Finset.subset_union_left (fun x hx => ?_)]
    · refine congrArg (_ * ·) (blend_off (F := amp β n (flat (layer n)))
        (fun σ τ h => congrArg (· / _) (mean_depends' _ _ h)) fun x hx =>
          Finset.disjoint_left.mp (record_disjoint c) hx)
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (mem_layer.mp hx).2.ge
    exact (c.positive x hx).le
  have h₁ := ((cube β n).dens_pos (flat Z) ρ).ne'
  have h₂ := ((cube β n).dens_pos (flat Z ∪ flat A) ρ).ne'
  have h₃ := ((cube β n).dens_pos (flat Z ∪ flat B) ρ).ne'
  have h₄ := ((cube β n).dens_pos (flat Z ∪ T) (blend T t ρ)).ne'
  rw [slope_left β c m x y,slope_right β c m x y,slope_record β c m x y,hz]
  change _ = (cube β n).dens (flat (layer n) ∪ T) (blend T t ρ) / _
  rw [ht,wave,kernel,scale_off β c,dens_off β c]
  change (cube β n).dens (flat Z ∪ flat A) ρ / (cube β n).dens (flat Z) ρ *
    ((cube β n).dens (flat Z ∪ flat B) ρ / (cube β n).dens (flat Z) ρ *
      ((cube β n).dens (flat Z ∪ T) (blend T t ρ) / (cube β n).dens (flat Z) ρ *
        (amp β n (flat (layer n)) ρ * scale β n Z A B ρ *
          (amp β n (flat (layer n) ∪ T) (blend T t ρ) * scale β n Z A B ρ *
            ((cube β n).dens (flat Z) ρ / (cube β n).dens (flat Z ∪ T) (blend T t ρ)))))) = _
  calc
    _ = (cube β n).dens (flat Z ∪ flat A) ρ * (cube β n).dens (flat Z ∪ flat B) ρ /
        (cube β n).dens (flat Z) ρ ^ 2 * scale β n Z A B ρ ^ 2 *
          (amp β n (flat (layer n)) ρ * amp β n (flat (layer n) ∪ T) (blend T t ρ)) := by
      field_simp
    _ = _ := by
      rw [hs]
      field_simp

/-- Average of an observation of the plane and the record. -/
theorem average_kernel (hf : Continuous F)
    (hd : DependsOn F ((flat (layer n) ∪ T : Finset Site) : Set Site)) :
    (∫ m, (cube β n).dens (flat Z) m * (∫ x, ∫ y, ∫ t, wave β n Z A B (pair A B m x y) *
      kernel β n Z A B T (blend T t (pair A B m x y)) * F (blend T t (pair A B m x y))
        ∂(cube β n).law (flat Z) T m ∂(cube β n).law (flat Z) (flat B) m
          ∂(cube β n).law (flat Z) (flat A) m) ∂haar) = (cube β n).expect F := by
  rw [(cube β n).expect_mean hf hd]
  refine Eq.trans ?_ ((integral_glue (A := A) (B := B) (T := T) (((cube β n).continuous_dens (flat (layer n) ∪ T)).mul hf)).trans
    (integral_congr_ae (.of_forall fun σ => mul_comm _ _)))
  refine integral_congr_ae (.of_forall fun m => ?_)
  simp only [Weight.integral_law,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h := slope_kernel β c m x y t
  have hz := ((cube β n).dens_pos (flat Z) m).ne'
  rw [eq_div_iff hz] at h
  change _ = (cube β n).dens (flat (layer n) ∪ T) (blend T t (pair A B m x y)) *
    F (blend T t (pair A B m x y))
  rw [← h]
  ring

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end
