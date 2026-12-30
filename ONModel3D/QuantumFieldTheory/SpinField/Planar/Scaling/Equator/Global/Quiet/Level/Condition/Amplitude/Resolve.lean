module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Resolve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Average the field wave and its resolution using the same observed
marginals. The first average recovers the plane weight. The second
one recovers the joint weight of the plane and the upper record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude

open Filter MeasureTheory UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Prior.Volume (Config Weight mem_layer flat_disjoint cover_flat record_apart
  record_disjoint mean mean_mean mean_depends' blend blend_off blend_of_notMem blend_comm
  pair pair_record haar integral_pair integral_glue integral_fiber)
open scoped Topology

variable {n : ℕ} (u : Mirror n) {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ}

theorem mean_amp {S R : Finset Site} (h : S ⊆ R) (σ : Config) :
    mean S (amp u R) σ = amp u S σ := congrFun (mean_mean (continuous_upper u) h) σ

section Record

variable (c : Equator.Prior.Cut n Z A B T)

include c

theorem slope_left (m x y : Config) : u.law.slope (flat Z) (flat A) m x =
    u.law.dens (flat Z ∪ flat A) (pair A B m x y) / u.law.dens (flat Z) (pair A B m x y) := by
  rw [Weight.slope,u.law.dens_depends (flat Z) (pair_record c m x y)]
  refine congrArg (· / _) (u.law.dens_depends _ fun i hi => ?_)
  refine (blend_of_notMem ?_).symm
  have h₁ := Finset.disjoint_left.mp (flat_disjoint c.right)
  have h₂ := Finset.disjoint_left.mp (flat_disjoint c.apart)
  exact (Finset.mem_union.mp hi).elim (fun h => h₁ h) (fun h => h₂ h)

theorem slope_right (m x y : Config) : u.law.slope (flat Z) (flat B) m y =
    u.law.dens (flat Z ∪ flat B) (pair A B m x y) / u.law.dens (flat Z) (pair A B m x y) := by
  rw [Weight.slope,u.law.dens_depends (flat Z) (pair_record c m x y)]
  refine congrArg (· / _) (u.law.dens_depends _ fun i hi => ?_)
  rw [pair,← blend_comm (flat_disjoint c.apart)]
  refine (blend_of_notMem ?_).symm
  have h₁ := Finset.disjoint_left.mp (flat_disjoint c.left)
  have h₂ := Finset.disjoint_right.mp (flat_disjoint c.apart)
  exact (Finset.mem_union.mp hi).elim (fun h => h₁ h) (fun h => h₂ h)

/-- At the glued configuration the conditional weights multiply to the
density of the plane divided by that of the record. -/
theorem slope_wave (m x y : Config) :
    u.law.slope (flat Z) (flat A) m x * (u.law.slope (flat Z) (flat B) m y *
      wave u Z A B (pair A B m x y) ^ 2) =
      u.law.dens (flat (layer n)) (pair A B m x y) / u.law.dens (flat Z) m := by
  have hd := fun S => (u.law.dens_pos S (pair A B m x y)).ne'
  rw [slope_left u c m x y,slope_right u c m x y,wave_sq,
    ← u.law.dens_depends (flat Z) (pair_record c m x y)]
  have h₁ := hd (flat Z)
  have h₂ := hd (flat Z ∪ flat A)
  have h₃ := hd (flat Z ∪ flat B)
  field_simp

theorem integral_wave (m : Config) (F : Config → ℝ) :
    (∫ x, ∫ y, wave u Z A B (pair A B m x y) ^ 2 * F (pair A B m x y)
      ∂u.law.law (flat Z) (flat B) m ∂u.law.law (flat Z) (flat A) m) =
      (∫ x, ∫ y, u.law.dens (flat (layer n)) (pair A B m x y) * F (pair A B m x y)
        ∂haar ∂haar) / u.law.dens (flat Z) m := by
  simp only [Weight.integral_law,← integral_const_mul]
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← mul_assoc (u.law.slope _ _ _ y),← mul_assoc,slope_wave u c]
  ring

theorem wave_norm (m : Config) :
    (∫ x, ∫ y, wave u Z A B (pair A B m x y) ^ 2
      ∂u.law.law (flat Z) (flat B) m ∂u.law.law (flat Z) (flat A) m) = 1 := by
  have h := integral_wave u c m fun _ => 1
  simp only [mul_one] at h
  rw [h,div_eq_one_iff_eq (u.law.dens_pos _ _).ne']
  have hj : Disjoint (flat Z ∪ flat A) (flat B) :=
    Finset.disjoint_union_left.mpr ⟨flat_disjoint c.right,flat_disjoint c.apart⟩
  have hy (x : Config) : (∫ y, u.law.dens (flat (layer n)) (pair A B m x y) ∂haar) =
      u.law.dens (flat Z ∪ flat A) (blend (flat A) x m) := by
    rw [← u.law.mean_dens (S := flat Z ∪ flat A) (T := flat (layer n))
      ((cover_flat c) ▸ Finset.subset_union_left)]
    exact integral_fiber hj ((cover_flat c) ▸ u.law.dens_depends _) _
  simp only [hy]
  rw [integral_fiber (flat_disjoint c.left) (u.law.dens_depends _),
    u.law.mean_dens Finset.subset_union_left]

/-- Average of an observation of the plane, taken first in the conditional state. -/
theorem average_wave (hf : Continuous F) (hd : DependsOn F (flat (layer n) : Set Site)) :
    (∫ m, u.law.dens (flat Z) m * (∫ x, ∫ y, wave u Z A B (pair A B m x y) ^ 2 *
      F (pair A B m x y) ∂u.law.law (flat Z) (flat B) m ∂u.law.law (flat Z) (flat A) m) ∂haar) =
      u.law.expect F := by
  rw [u.law.expect_mean hf hd]
  refine Eq.trans ?_ ((integral_pair A B ((u.law.continuous_dens (flat (layer n))).mul hf)).trans
    (integral_congr_ae (.of_forall fun σ => mul_comm _ _)))
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only
  rw [integral_wave u c,mul_div_cancel₀ _ (u.law.dens_pos _ _).ne']
  rfl

theorem scale_off (t ρ : Config) : scale u Z A B (blend T t ρ) = scale u Z A B ρ :=
  blend_off (scale_depends u Z A B) fun _ hx =>
    Finset.disjoint_left.mp (record_disjoint c) ((cover_flat c) ▸ hx)

theorem dens_off (t ρ : Config) : u.law.dens (flat Z) (blend T t ρ) = u.law.dens (flat Z) ρ :=
  blend_off (u.law.dens_depends _) fun _ hx => Finset.disjoint_left.mp (record_apart c).1 hx

theorem resolve (ρ : Config) :
    (∫ t, kernel u Z A B T (blend T t ρ) ∂u.law.law (flat Z) T ρ) = wave u Z A B ρ := by
  have hd : DependsOn (amp u (flat (layer n) ∪ T)) ((flat (layer n) ∪ T : Finset Site) : Set Site) :=
    mean_depends' _ _
  rw [Weight.integral_law]
  have h (t : Config) : u.law.slope (flat Z) T ρ t * kernel u Z A B T (blend T t ρ) =
      amp u (flat (layer n) ∪ T) (blend T t ρ) * scale u Z A B ρ := by
    have h₁ := (u.law.dens_pos (flat Z) ρ).ne'
    have h₂ := (u.law.dens_pos (flat Z ∪ T) (blend T t ρ)).ne'
    rw [Weight.slope,kernel,scale_off u c,dens_off u c]
    field_simp
  simp only [h]
  rw [integral_mul_const,integral_fiber (record_disjoint c) hd,mean_amp u Finset.subset_union_left]
  rfl

theorem resolve_pair (m x y : Config) :
    (∫ t, kernel u Z A B T (blend T t (pair A B m x y)) ∂u.law.law (flat Z) T m) =
      wave u Z A B (pair A B m x y) := by
  rw [← resolve u c,u.law.law_congr T (pair_record c m x y)]

theorem slope_record (m x y t : Config) : u.law.slope (flat Z) T m t =
    u.law.dens (flat Z ∪ T) (blend T t (pair A B m x y)) / u.law.dens (flat Z) m := by
  rw [← u.law.slope_congr T (pair_record c m x y),Weight.slope,
    u.law.dens_depends (flat Z) (pair_record c m x y)]

theorem slope_kernel (m x y t : Config) :
    u.law.slope (flat Z) (flat A) m x * (u.law.slope (flat Z) (flat B) m y *
      (u.law.slope (flat Z) T m t * (wave u Z A B (pair A B m x y) *
        kernel u Z A B T (blend T t (pair A B m x y))))) =
      u.law.dens (flat (layer n) ∪ T) (blend T t (pair A B m x y)) /
        u.law.dens (flat Z) m := by
  let ρ := pair A B m x y
  have hz : u.law.dens (flat Z) m = u.law.dens (flat Z) ρ :=
    (u.law.dens_depends (flat Z) (pair_record c m x y)).symm
  have hs := scale_sq u Z A B ρ
  have ht : u.law.dens (flat (layer n) ∪ T) (blend T t ρ) =
      amp u (flat (layer n) ∪ T) (blend T t ρ) * amp u (flat (layer n)) ρ := by
    rw [dens_amp u Finset.subset_union_left (fun x hx => ?_)]
    · refine congrArg (_ * ·) (blend_off (F := amp u (flat (layer n)))
        (mean_depends' _ _) fun x hx =>
          Finset.disjoint_left.mp (record_disjoint c) hx)
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (mem_layer.mp hx).2.ge
    exact (c.positive x hx).le
  have h₁ := (u.law.dens_pos (flat Z) ρ).ne'
  have h₂ := (u.law.dens_pos (flat Z ∪ flat A) ρ).ne'
  have h₃ := (u.law.dens_pos (flat Z ∪ flat B) ρ).ne'
  have h₄ := (u.law.dens_pos (flat Z ∪ T) (blend T t ρ)).ne'
  rw [slope_left u c m x y,slope_right u c m x y,slope_record u c m x y,hz]
  change _ = u.law.dens (flat (layer n) ∪ T) (blend T t ρ) / _
  rw [ht,wave,kernel,scale_off u c,dens_off u c]
  change u.law.dens (flat Z ∪ flat A) ρ / u.law.dens (flat Z) ρ *
    (u.law.dens (flat Z ∪ flat B) ρ / u.law.dens (flat Z) ρ *
      (u.law.dens (flat Z ∪ T) (blend T t ρ) / u.law.dens (flat Z) ρ *
        (amp u (flat (layer n)) ρ * scale u Z A B ρ *
          (amp u (flat (layer n) ∪ T) (blend T t ρ) * scale u Z A B ρ *
            (u.law.dens (flat Z) ρ / u.law.dens (flat Z ∪ T) (blend T t ρ)))))) = _
  calc
    _ = u.law.dens (flat Z ∪ flat A) ρ * u.law.dens (flat Z ∪ flat B) ρ /
        u.law.dens (flat Z) ρ ^ 2 * scale u Z A B ρ ^ 2 *
          (amp u (flat (layer n)) ρ * amp u (flat (layer n) ∪ T) (blend T t ρ)) := by
      field_simp
    _ = _ := by
      rw [hs]
      field_simp

/-- Average of an observation of the plane and the record. -/
theorem average_kernel (hf : Continuous F)
    (hd : DependsOn F ((flat (layer n) ∪ T : Finset Site) : Set Site)) :
    (∫ m, u.law.dens (flat Z) m * (∫ x, ∫ y, ∫ t, wave u Z A B (pair A B m x y) *
      kernel u Z A B T (blend T t (pair A B m x y)) * F (blend T t (pair A B m x y))
        ∂u.law.law (flat Z) T m ∂u.law.law (flat Z) (flat B) m
          ∂u.law.law (flat Z) (flat A) m) ∂haar) = u.law.expect F := by
  rw [u.law.expect_mean hf hd]
  refine Eq.trans ?_ ((integral_glue (A := A) (B := B) (T := T) ((u.law.continuous_dens (flat (layer n) ∪ T)).mul hf)).trans
    (integral_congr_ae (.of_forall fun σ => mul_comm _ _)))
  refine integral_congr_ae (.of_forall fun m => ?_)
  simp only [Weight.integral_law,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h := slope_kernel u c m x y t
  have hz := (u.law.dens_pos (flat Z) m).ne'
  rw [eq_div_iff hz] at h
  change _ = u.law.dens (flat (layer n) ∪ T) (blend T t (pair A B m x y)) *
    F (blend T t (pair A B m x y))
  rw [← h]
  ring

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude
end
