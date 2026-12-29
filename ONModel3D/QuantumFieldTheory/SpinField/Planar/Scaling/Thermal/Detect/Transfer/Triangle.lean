module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Definition

import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import MaximalCorrelation.Axis
import MaximalCorrelation.Covariance

/-! The mirror seminorm of a row satisfies the triangle inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Shell
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection IsLocalL2 sq_le_of_quadratic)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

theorem mirror_pair_nonneg (hν : Row β ν) (hX : Measurable X)
    (hx : MemLp X 2 ν.toMeasure) (hs : DependsOn X (box r : Set Site)) (hr : r ≤ s) :
    0 ≤ ∫ σ, X σ * X (σ ∘ axisReflection 2 (2 * s)) ∂ν.toMeasure := by
  have hm := hν.reflected
  have hp := (Normal.axis 2).mirror_preserving hm (2 * s)
  have ha : (Normal.axis 2).mirror (2 * s) '' (box r : Set Site) ⊆
      {x | (2 : ℤ) * s ≤ (Normal.axis 2).ht x} := by
    rintro _ ⟨x, hx', rfl⟩
    change (2 : ℤ) * s ≤ (Normal.axis 2).ht ((Normal.axis 2).mirror (2 * s) x)
    rw [Normal.ht_mirror, Normal.axis_ht]
    have h := (norm_le_pi_norm x (2 : Fin 3)).trans (mem_box_norm.mp hx')
    rw [Int.norm_eq_abs] at h
    have hh : |x 2| ≤ (r : ℤ) := by exact_mod_cast h
    have := (le_abs_self _).trans hh
    omega
  have hl : IsLocalL2 ν.toMeasure (box r : Set Site) X := ⟨hX, hx, hs⟩
  have h := (Normal.axis 2).mirror_positive hm _ _ ((box r).finite_toSet.image _)
    ha _ (hl.pullback hp)
  have hi (σ : SpinConfiguration 2) :
      (σ ∘ (Normal.axis 2).mirror (2 * s)) ∘ (Normal.axis 2).mirror (2 * s) = σ :=
    funext fun x => congrArg σ ((Normal.axis 2).mirror_involutive (2 * s) x)
  rw [← Normal.axis_mirror]
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards with σ
  rw [hi, mul_comm]

theorem mirror_sq (hν : Row β ν) (hX : Measurable X)
    (hx : MemLp X 2 ν.toMeasure) (hs : DependsOn X (box r : Set Site)) (hr : r ≤ s) :
    mirror ν X s ^ 2 = ∫ σ, X σ * X (σ ∘ axisReflection 2 (2 * s)) ∂ν.toMeasure :=
  Real.sq_sqrt (mirror_pair_nonneg hν hX hx hs hr)

private def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (X Y : Observable) : ℝ :=
  ∫ σ, X σ * Y (σ ∘ axisReflection 2 (2 * s)) ∂ν.toMeasure

private theorem pair_expand (hν : Row β ν)
    (hx : MemLp X 2 ν.toMeasure) (hy : MemLp Y 2 ν.toMeasure) (s : ℕ) (t : ℝ) :
    pair ν s (t • X + Y) (t • X + Y) =
      pair ν s X X * (t * t) + (pair ν s X Y + pair ν s Y X) * t + pair ν s Y Y := by
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (2 * s)
  have hp : MeasurePreserving θ ν.toMeasure ν.toMeasure := by
    simpa only [Normal.axis_mirror] using
      (Normal.axis 2).mirror_preserving hν.reflected (2 * s)
  have hX : MemLp (fun σ => X (θ σ)) 2 ν.toMeasure := hx.comp_measurePreserving hp
  have hY : MemLp (fun σ => Y (θ σ)) 2 ν.toMeasure := hy.comp_measurePreserving hp
  unfold pair
  erw [← integral_add (hx.integrable_mul hY) (hy.integrable_mul hX),
    ← integral_mul_const, ← integral_mul_const,
    ← integral_add ((hx.integrable_mul hX).mul_const _)
      (((hx.integrable_mul hY).add (hy.integrable_mul hX)).mul_const _),
    ← integral_add _ (hy.integrable_mul hY)]
  · refine integral_congr_ae ?_
    filter_upwards with σ
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, θ]
    ring
  exact ((hx.integrable_mul hX).mul_const _).add
    (((hx.integrable_mul hY).add (hy.integrable_mul hX)).mul_const _)

theorem mirror_add_le (hν : Row β ν) (hX : Measurable X)
    (hx : MemLp X 2 ν.toMeasure) (hs : DependsOn X (box r : Set Site))
    (hY : Measurable Y) (hy : MemLp Y 2 ν.toMeasure) (ht : DependsOn Y (box r : Set Site))
    (hr : r ≤ s) :
    mirror ν (X + Y) s ≤ mirror ν X s + mirror ν Y s := by
  have ha : IsLocalL2 ν.toMeasure (box r : Set Site) X := ⟨hX, hx, hs⟩
  have hb : IsLocalL2 ν.toMeasure (box r : Set Site) Y := ⟨hY, hy, ht⟩
  have hc : ((pair ν s X Y + pair ν s Y X) / 2) ^ 2 ≤ pair ν s X X * pair ν s Y Y := by
    apply sq_le_of_quadratic
    intro t
    have hf := (ha.smul t).add hb
    have ht' : 0 ≤ pair ν s (t • X + Y) (t • X + Y) :=
      mirror_pair_nonneg hν hf.measurable hf.memLp hf.dependsOn hr
    rw [pair_expand hν hx hy] at ht'
    linarith only [ht']
  have hd : (pair ν s X Y + pair ν s Y X) / 2 ≤ mirror ν X s * mirror ν Y s := by
    apply le_of_sq_le_sq _ (mul_nonneg (mirror_nonneg ..) (mirror_nonneg ..))
    rw [mul_pow, mirror_sq hν hX hx hs hr, mirror_sq hν hY hy ht hr]
    exact hc
  apply le_of_sq_le_sq _ (add_nonneg (mirror_nonneg ..) (mirror_nonneg ..))
  have he := ha.add hb
  rw [add_sq, mirror_sq hν he.measurable he.memLp he.dependsOn hr,
    mirror_sq hν hX hx hs hr, mirror_sq hν hY hy ht hr]
  change pair ν s (X + Y) (X + Y) ≤ pair ν s X X + _ + pair ν s Y Y
  have hu := pair_expand hν hx hy s 1
  rw [one_smul] at hu
  linarith only [hu, hd]

theorem mirror_sub_le (hν : Row β ν) (hX : Measurable X)
    (hx : MemLp X 2 ν.toMeasure) (hs : DependsOn X (box r : Set Site))
    (hY : Measurable Y) (hy : MemLp Y 2 ν.toMeasure) (ht : DependsOn Y (box r : Set Site))
    (hr : r ≤ s) :
    mirror ν (X - Y) s ≤ mirror ν X s + mirror ν Y s := by
  have he : DependsOn (-Y) (box r : Set Site) := fun _ _ h => congrArg Neg.neg (ht h)
  have hg := mirror_add_le hν hX hx hs hY.neg hy.neg he hr
  have hneg : mirror ν (-Y) s = mirror ν Y s := by
    simp only [mirror, Pi.neg_apply, neg_mul_neg]
  rwa [← sub_eq_add_neg, hneg] at hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
