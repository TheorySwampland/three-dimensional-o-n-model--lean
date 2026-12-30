module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integrate the empty lower half with the plane fixed. One upper
Boltzmann insertion gives the overlap with the vacuum and the product
with the reflected insertion gives the squared normalizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open MeasureTheory Finset StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open Equator.Prior.Volume (Config Weight haar mean mean_mul mean_depends' blend blend_of_mem
  blend_of_notMem continuous_blend reflect reflect_preserving continuous_reflect mem_high mem_layer
  fold fold_zero fold_plane integral_mean_mul_of integrable cube cube_fits)
open Equator.Prior (flat)
open Equator.Plane (Bit layer sample)
open Equator.Plane.Bridge (Row hit measurable_hit agree area)
open Amplitude (Mirror upper normal product normal_pos amp upper_depends continuous_upper upper_pos)

variable {n : ℕ} {s : Finset Bit} (u : Mirror n)

def half (σ : Config) := ∑ i ∈ box n, Amplitude.field u i * (σ i).val 0

theorem continuous_half : Continuous (half u) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (ExternalField.Decay.continuous_coord i 0)

theorem half_local : DependsOn (half u) (box n : Set Site) :=
  fun _ _ h => sum_congr rfl fun i hi => by rw [h i hi]

theorem upper_ratio (σ : Config) :
    upper u σ = normal (blank n) / normal u * (Real.exp (half u σ) * upper (blank n) σ) := by
  have hz (i) : Amplitude.field (blank n) i = 0 := by
    simp [Amplitude.field,blank,Cut.extend]
  simp only [upper,Cut.part,hz,zero_mul,sum_const_zero,add_zero,Real.exp_add,half]
  have h := (normal_pos (blank n)).ne'
  field_simp

theorem blank_product (σ : Config) :
    (cube n).f σ = upper (blank n) σ * upper (blank n) (reflect σ) := by
  rw [← blank_weight,product]

theorem full_integral :
    (∫ σ, Real.exp (half u σ + half u (reflect σ)) ∂(sample n).toMeasure) =
      (normal u / normal (blank n))^2 := by
  have hd : DependsOn (fun σ => Real.exp (half u σ + half u (reflect σ))) (box n : Set Site) :=
    fun _ _ h => congrArg Real.exp (congrArg₂ (· + ·) (half_local u h)
      (half_local u fun i hi => h _ (Equator.Prior.Volume.fold_box.mpr hi)))
  rw [Equator.Prior.Volume.cube_integral (F := fun σ => Real.exp (half u σ + half u (reflect σ))) (Subset.refl _)
    ((continuous_half u).add ((continuous_half u).comp continuous_reflect)).rexp hd]
  have hu := (normal_pos u).ne'
  have hz := (normal_pos (blank n)).ne'
  have he (σ : Config) : Real.exp (half u σ + half u (reflect σ)) * (cube n).f σ =
      (normal u / normal (blank n))^2 * u.law.f σ := by
    rw [blank_product,product,upper_ratio u,upper_ratio u,Real.exp_add]
    field_simp
  simp only [Weight.expect,he,integral_const_mul,u.law.one,mul_one]

theorem mean_cross (σ : Config) :
    mean (flat (layer n)) (fun τ => upper u τ * upper (blank n) (reflect τ)) σ =
      overlap u (blank n) σ := by
  let S := flat (layer n)
  let C := (box n).filter fun i => 0 < i 0
  let h : Cut.Factors (fun τ => upper u τ * upper (blank n) (reflect τ)) C S :=
    ⟨upper u,fun τ => upper (blank n) (reflect τ),continuous_upper u,
      (continuous_upper _).comp continuous_reflect,upper_pos u,fun _ => upper_pos _ _,by
        intro τ ρ he
        refine upper_depends u fun i hi => he i ?_
        obtain ⟨hb,ht⟩ := mem_high.mp hi
        rcases ht.eq_or_lt with ht|ht
        · exact mem_union_right _ (mem_layer.mpr ⟨hb,ht.symm⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨hb,ht⟩),by
        intro τ ρ he
        refine upper_depends _ fun i hi => he (fold i) fun hc => ?_
        have := (mem_high.mp hi).2
        have := (mem_filter.mp hc).2
        rw [fold_zero] at this
        omega,fun _ => rfl⟩
  have hr (τ : Config) : reflect (blend S σ τ) = blend S σ (reflect τ) := by
    funext i
    change blend S σ τ (fold i) = _
    by_cases hi : i ∈ S
    · rw [fold_plane (mem_layer.mp hi).2,blend_of_mem hi,blend_of_mem hi]
    have hm : fold i ∉ S := by
      intro hm
      obtain ⟨hh,ht⟩ := mem_layer.mp hm
      rw [fold_zero] at ht
      exact hi (mem_layer.mpr ⟨Equator.Prior.Volume.fold_box.mp hh,by omega⟩)
    rw [blend_of_notMem hm,blend_of_notMem hi]
    rfl
  refine (h.mean_eq (Subset.refl _) σ).trans (congrArg (amp u S σ * ·) ?_)
  change (∫ τ, upper (blank n) (reflect (blend S σ τ)) ∂haar) = _
  simp only [hr]
  have hi := integral_map (μ := haar) continuous_reflect.measurable.aemeasurable
    (f := fun τ => upper (blank n) (blend S σ τ))
    ((continuous_upper _).comp ((continuous_blend S).comp (Continuous.prodMk_right σ))).aestronglyMeasurable
  rw [reflect_preserving.map_eq] at hi
  exact hi.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
end
