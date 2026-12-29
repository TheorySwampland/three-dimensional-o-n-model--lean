module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Averages of the conditional state over the measured angles

At every value of the measured angles the conditional wave function has
norm one, and it is the average of the resolved kernels. Averages with
the actual weight of the measured angles are expectations in the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open UniqueCFT.Entropy
open Plane (layer place)

variable {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ} {σ τ ρ : Config}

namespace Weight

variable (w : Weight) {S R : Finset Site}

theorem slope_congr (R : Finset Site) (h : ∀ x ∈ S, σ x = τ x) : w.slope S R σ = w.slope S R τ := by
  funext ρ
  rw [slope,slope,w.dens_depends S h]
  refine congrArg (· / _) (w.dens_depends _ fun x hx => ?_)
  by_cases hr : x ∈ R
  · rw [blend_of_mem hr,blend_of_mem hr]
  rw [blend_of_notMem hr,blend_of_notMem hr]
  exact h x ((Finset.mem_union.mp hx).resolve_right hr)

theorem law_congr (R : Finset Site) (h : ∀ x ∈ S, σ x = τ x) : w.law S R σ = w.law S R τ := by
  rw [law,law,w.slope_congr R h]

end Weight

/-- Put the two ends into a configuration that carries the measured angles. -/
def pair (A B : Finset Sweep.Site) (m x y : Config) : Config :=
  blend (flat B) y (blend (flat A) x m)

theorem continuous_pair (A B : Finset Sweep.Site) :
    Continuous fun p : (Config × Config) × Config => pair A B p.1.1 p.1.2 p.2 :=
  (continuous_blend _).comp (continuous_snd.prodMk ((continuous_blend _).comp
    ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst))))

theorem integral_pair (A B : Finset Sweep.Site) (hf : Continuous F) :
    (∫ m, ∫ x, ∫ y, F (pair A B m x y) ∂haar ∂haar ∂haar) = ∫ σ, F σ ∂haar := by
  have hc : Continuous fun ρ => ∫ y, F (blend (flat B) y ρ) ∂haar :=
    continuous_parameter (f := fun p : Config × Config => F (blend (flat B) p.2 p.1))
      (hf.comp ((continuous_blend _).comp continuous_swap))
  exact (integral_out (flat A) hc).trans (integral_out (flat B) hf)

section Record

variable (c : Cut n Z A B T)

include c

theorem pair_record (m x y : Config) : ∀ i ∈ flat Z, pair A B m x y i = m i := by
  intro i hi
  rw [pair,blend_of_notMem (Finset.disjoint_left.mp (flat_disjoint c.right) hi),
    blend_of_notMem (Finset.disjoint_left.mp (flat_disjoint c.left) hi)]

theorem slope_left (m x y : Config) : (cube n).slope (flat Z) (flat A) m x =
    (cube n).dens (flat Z ∪ flat A) (pair A B m x y) / (cube n).dens (flat Z) (pair A B m x y) := by
  rw [Weight.slope,(cube n).dens_depends (flat Z) (pair_record c m x y)]
  refine congrArg (· / _) ((cube n).dens_depends _ fun i hi => ?_)
  refine (blend_of_notMem ?_).symm
  have h₁ := Finset.disjoint_left.mp (flat_disjoint c.right)
  have h₂ := Finset.disjoint_left.mp (flat_disjoint c.apart)
  exact (Finset.mem_union.mp hi).elim (fun h => h₁ h) (fun h => h₂ h)

theorem slope_right (m x y : Config) : (cube n).slope (flat Z) (flat B) m y =
    (cube n).dens (flat Z ∪ flat B) (pair A B m x y) / (cube n).dens (flat Z) (pair A B m x y) := by
  rw [Weight.slope,(cube n).dens_depends (flat Z) (pair_record c m x y)]
  refine congrArg (· / _) ((cube n).dens_depends _ fun i hi => ?_)
  rw [pair,← blend_comm (flat_disjoint c.apart)]
  refine (blend_of_notMem ?_).symm
  have h₁ := Finset.disjoint_left.mp (flat_disjoint c.left)
  have h₂ := Finset.disjoint_right.mp (flat_disjoint c.apart)
  exact (Finset.mem_union.mp hi).elim (fun h => h₁ h) (fun h => h₂ h)

/-- At the glued configuration the conditional weights multiply to the
density of the plane divided by that of the record. -/
theorem slope_wave (m x y : Config) :
    (cube n).slope (flat Z) (flat A) m x * ((cube n).slope (flat Z) (flat B) m y *
      wave n Z A B (pair A B m x y) ^ 2) =
      (cube n).dens (flat (layer n)) (pair A B m x y) / (cube n).dens (flat Z) m := by
  have hd := fun S => ((cube n).dens_pos S (pair A B m x y)).ne'
  rw [slope_left c m x y,slope_right c m x y,wave_sq,
    ← (cube n).dens_depends (flat Z) (pair_record c m x y)]
  have h₁ := hd (flat Z)
  have h₂ := hd (flat Z ∪ flat A)
  have h₃ := hd (flat Z ∪ flat B)
  field_simp

theorem integral_wave (m : Config) (F : Config → ℝ) :
    (∫ x, ∫ y, wave n Z A B (pair A B m x y) ^ 2 * F (pair A B m x y)
      ∂(cube n).law (flat Z) (flat B) m ∂(cube n).law (flat Z) (flat A) m) =
      (∫ x, ∫ y, (cube n).dens (flat (layer n)) (pair A B m x y) * F (pair A B m x y)
        ∂haar ∂haar) / (cube n).dens (flat Z) m := by
  simp only [Weight.integral_law,← integral_const_mul]
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← mul_assoc ((cube n).slope _ _ _ y),← mul_assoc,slope_wave c]
  ring

theorem wave_norm (m : Config) :
    (∫ x, ∫ y, wave n Z A B (pair A B m x y) ^ 2
      ∂(cube n).law (flat Z) (flat B) m ∂(cube n).law (flat Z) (flat A) m) = 1 := by
  have h := integral_wave c m fun _ => 1
  simp only [mul_one] at h
  rw [h,div_eq_one_iff_eq ((cube n).dens_pos _ _).ne']
  have hj : Disjoint (flat Z ∪ flat A) (flat B) :=
    Finset.disjoint_union_left.mpr ⟨flat_disjoint c.right,flat_disjoint c.apart⟩
  have hy (x : Config) : (∫ y, (cube n).dens (flat (layer n)) (pair A B m x y) ∂haar) =
      (cube n).dens (flat Z ∪ flat A) (blend (flat A) x m) := by
    rw [← (cube n).mean_dens (S := flat Z ∪ flat A) (T := flat (layer n))
      ((cover_flat c) ▸ Finset.subset_union_left)]
    exact integral_fiber hj ((cover_flat c) ▸ (cube n).dens_depends _) _
  simp only [hy]
  rw [integral_fiber (flat_disjoint c.left) ((cube n).dens_depends _),
    (cube n).mean_dens Finset.subset_union_left]

/-- Average of an observation of the plane, taken first in the conditional state. -/
theorem average_wave (hf : Continuous F) (hd : DependsOn F (flat (layer n) : Set Site)) :
    (∫ m, (cube n).dens (flat Z) m * (∫ x, ∫ y, wave n Z A B (pair A B m x y) ^ 2 *
      F (pair A B m x y) ∂(cube n).law (flat Z) (flat B) m ∂(cube n).law (flat Z) (flat A) m) ∂haar) =
      (cube n).expect F := by
  rw [(cube n).expect_mean hf hd]
  refine Eq.trans ?_ ((integral_pair A B (((cube n).continuous_dens (flat (layer n))).mul hf)).trans
    (integral_congr_ae (.of_forall fun σ => mul_comm _ _)))
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only
  rw [integral_wave c,mul_div_cancel₀ _ ((cube n).dens_pos _ _).ne']
  rfl

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
