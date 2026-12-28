module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Modal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Vacuum

/-! Cauchy–Schwarz on the radial Hilbert space pays only the ordinary
L² cost of the local detector. The finite orbit selects the correct
vanishing order before summing the mesh scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic Points Proper)
open Insertion.Radial (state inv_ne inv_radius inv_injective)
open Stress.Geometry

variable {x : Point 2} {r : Spacing} {f g : RealTest}

open Shear.Positive (vacuum projection)

variable {k : Fin 3} {A C R : ℝ}

theorem extract_point (V : Magnetic K Δ) (i : Fin 4) (y : Config 2 2)
    (hz : k = 2 → ⟪V,vacuum K Δ⟫ = 0)
    (hA : 0 < A)
    (hW : Supported f g y → weight Δ (relative x y) ≤ A)
    (hU : Supported f g y → ∀ j,
      ‖projection K Δ k (orient j false (relative x y)) r.val‖ ≤ R) :
    ‖extract k i (fun j s => sample K Δ V x r.val f g j s y)‖ ≤
      ‖mass f g y‖ * (A * (4 * (‖V‖ * R))) := by
  simp only [sample, extract_mul]
  by_cases he : mass f g y = 0
  · simp [he]
  have hy := mass_support f g (subset_tsupport _ he)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (weight_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hW hy) (extraction_le V i hz (hU hy))
    (norm_nonneg _) hA.le) (norm_nonneg _)

theorem extract_bound (V : Magnetic K Δ) (i : Fin 4) (hh : Far x r f g)
    (hz : k = 2 → ⟪V,vacuum K Δ⟫ = 0)
    (hf : (∫ y, |f y|) ≤ C) (hg : (∫ y, |g y|) ≤ C)
    (hA : 0 < A) (hR : 0 ≤ R)
    (hW : ∀ y, Supported f g y → weight Δ (relative x y) ≤ A)
    (hU : ∀ y, Supported f g y → ∀ j,
      ‖projection K Δ k (orient j false (relative x y)) r.val‖ ≤ R) :
    ‖∫ y, extract k i (fun j s => sample K Δ V x r.val f g j s y)‖ ≤
      4 * (C*C*A * (R * ‖V‖)) := by
  have hc : 0 ≤ C := (integral_nonneg (fun y => abs_nonneg (f y))).trans hf
  have hm := (mass_integrable hh.left hh.right).norm.mul_const (A * (4 * (‖V‖ * R)))
  refine (norm_integral_le_of_norm_le hm (Eventually.of_forall fun y =>
    extract_point V i y hz hA (hW y) (hU y))).trans ?_
  rw [integral_mul_const, mass_norm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hf hg
    (integral_nonneg fun y => abs_nonneg (g y)) hc) (by positivity)).trans_eq ?_
  ring

open Scaling QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem probe_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (P : localSpace μ x r.val) (hh : Far x r f g) (hs : Symmetry hm x f g k P)
    (hf : (∫ y, |f y|) ≤ C) (hg : (∫ y, |g y|) ≤ C)
    (hA : 0 < A) (hR : 0 ≤ R)
    (hW : ∀ y, Supported f g y → weight Δ (relative x y) ≤ A)
    (hU : ∀ y, Supported f g y → ∀ j,
      ‖projection K Δ k (orient j false (relative x y)) r.val‖ ≤ R) :
    ‖⟪(P : Space μ),probe hm f g 0⟫‖ ≤ C*C*A * (R * ‖P‖) := by
  let V := Window.contraction hν hS h hm x r P
  have hz : k = 2 → ⟪V,vacuum K Δ⟫ = 0 := fun he =>
    (Window.contraction_vacuum hν hS h hm x r P).trans (hs.centered he)
  refine sum_bound hm _ hs fun i => ?_
  have hc := magneticExtension_conformal hν hS h
  have hsamp (j s) := sample_inner hν hS h hm P hh j s
  simp_rw [hsamp]
  rw [extract_integral k i (sample_integrable hc hh V)]
  refine (extract_bound V i hh hz hf hg hA hR hW hU).trans ?_
  have hn := Window.contraction_norm hν hS h hm x r P
  have hp : 0 ≤ C * C * A := mul_nonneg (mul_self_nonneg _) hA.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn hR) hp) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair
end
