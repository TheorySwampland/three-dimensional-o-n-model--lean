module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Variation
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Ring

/-! A coordinate pair with an exterior insertion, for the radial identity
of embedding/association/longitudinal.md, lines 40–49. The single-site
flow fixes the inserted spin, so the insertion needs only continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Infrared
open Hidden (far)
open Critical.Cut

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x a : Site} {i j : Fin N} {F : Spin N → ℝ}

def dot (A : Finset (Fin N)) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  ∑ k ∈ A, (σ x).val k * (σ y).val k

theorem continuous_dot (A : Finset (Fin N)) (x y : Site) : Continuous (dot A x y) :=
  continuous_finsetSum A fun k _ => continuous_cross k k x y

theorem dot_comm (A : Finset (Fin N)) (x y : Site) (σ : SpinConfiguration N) :
    dot A x y σ = dot A y x σ :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add_compl (A : Finset (Fin N)) (x : Site) (σ : SpinConfiguration N) :
    dot A x x σ + dot Aᶜ x x σ = 1 := by
  simp only [dot, ← sq, Finset.sum_add_sum_compl]
  rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]

theorem dot_compl (A : Finset (Fin N)) (x : Site) (σ : SpinConfiguration N) :
    dot Aᶜ x x σ = 1 - dot A x x σ :=
  eq_sub_of_add_eq (by rw [add_comm, dot_add_compl])

private theorem hasDerivAt_inserted_pair (hij : i ≠ j) (hxa : x ≠ a)
    (F : Spin N → ℝ) (t : ℝ) (σ : SpinConfiguration N) :
    HasDerivAt (fun r => cross i j x x (flow (generator i j) (speed {x}) r σ) *
      F (flow (generator i j) (speed {x}) r σ a))
      (realPart j i x x (flow (generator i j) (speed {x}) t σ) *
        F (flow (generator i j) (speed {x}) t σ a)) t := by
  let B := generator i j
  have ha (r : ℝ) : flow (generator i j) (speed {x}) r σ a = σ a := by
    apply Subtype.ext
    rw [flow_apply, speed_apply, ite_eq_right (mt Finset.mem_singleton.mp hxa.symm),
      mul_zero, Generator.rotation_zero_apply]
  simp only [ha]
  let v := (flow B (speed {x}) t σ x).val
  have hd (k : Fin N) :
      HasDerivAt (fun r => (flow B (speed {x}) r σ x).val k) (B.op v k) t := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_flow B (speed {x}) t σ x)).congr_deriv ?_
    rw [speed_apply, ite_eq_left (Finset.mem_singleton_self x), one_smul]
    rfl
  have hj : B.op v j = -v i := by
    simp [B, generator, planeGenerator_apply, EuclideanSpace.inner_single_left, hij.symm]
  refine (((hd i).mul (hd j)).mul_const (F (σ a))).congr_deriv ?_
  change (B.op v i * v j + v i * B.op v j) * _ = (v j * v j - v i * v i) * _
  rw [hj, show B.op v i = v j from generator_first hij _, mul_neg, sub_eq_add_neg]

theorem pair_variation_covariance (hg : IsGibbsState β ν) (hij : i ≠ j) (hxa : x ≠ a)
    (hF : Continuous F) :
    covariance (fun σ => (σ x).val j ^ 2 - (σ x).val i ^ 2) (fun σ => F (σ a)) ν.toMeasure =
    β * covariance (fun σ => ∑ e ∈ incidentBonds {x},
      (((σ x).val i)^2 * ((σ x).val j * (σ (far x e)).val j) -
       ((σ x).val j)^2 * ((σ x).val i * (σ (far x e)).val i)))
      (fun σ => F (σ a)) ν.toMeasure := by
  let X (σ : SpinConfiguration N) := F (σ a)
  let P (σ : SpinConfiguration N) := (σ x).val j ^ 2 - (σ x).val i ^ 2
  let Q (σ : SpinConfiguration N) := ∑ e ∈ incidentBonds {x},
    (((σ x).val i)^2 * ((σ x).val j * (σ (far x e)).val j) -
     ((σ x).val j)^2 * ((σ x).val i * (σ (far x e)).val i))
  have hX : Continuous X := hF.comp (continuous_apply a)
  have hp (σ : SpinConfiguration N) : realPart j i x x σ = P σ := by
    simp only [Critical.Cut.realPart, cross, P, sq]
  have hP : Continuous P := (continuous_realPart j i x x).congr hp
  have hq (σ : SpinConfiguration N) :
      cross i j x x σ * score (generator i j) (speed {x}) σ = Q σ := by
    rw [score, speed_support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [generator_current]
    simp only [mem_incident, Finset.mem_singleton] at he
    by_cases h₁ : e.1 = x
    · by_cases h₂ : target e = x <;>
        simp [difference, speed_apply, current, cross, far, h₁, h₂] <;> ring
    · have h₂ := he.resolve_left h₁
      simp [difference, speed_apply, current, cross, far, h₁, h₂]
      ring
  have hQ : Continuous Q :=
    ((continuous_cross i j x x).mul (continuous_score (generator i j) (speed {x}))).congr hq
  have h₀ : (∫ σ, P σ ∂ν.toMeasure) = β * ∫ σ, Q σ ∂ν.toMeasure :=
    Hidden.pair_variation hg hij x
  have h₁ : (∫ σ, P σ * X σ ∂ν.toMeasure) = β * ∫ σ, Q σ * X σ ∂ν.toMeasure := by
    have hw := gibbs_variation hg (generator i j) (speed {x})
      ((continuous_cross i j x x).mul hX) ((continuous_realPart j i x x).mul hX)
      (hasDerivAt_inserted_pair hij hxa F)
    simpa only [Pi.mul_apply, hp, mul_right_comm _ (X _), hq] using hw
  change covariance P X ν.toMeasure = β * covariance Q X ν.toMeasure
  have hm : MemLp X 2 ν.toMeasure := hX.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [covariance_eq_sub (hP.memLp_of_hasCompactSupport (.of_compactSpace _)) hm,
    covariance_eq_sub (hQ.memLp_of_hasCompactSupport (.of_compactSpace _)) hm]
  simp only [Pi.mul_apply, h₀, h₁, mul_sub, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
