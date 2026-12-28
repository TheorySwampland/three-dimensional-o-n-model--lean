module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Family

/-! Strong radial convergence of one six-pair stress insertion.
Its norm is determined by the same two-width magnetic profile as in
the compact scalar limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry MeasureTheory Scaling NonGaussian
open QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff RealInnerProductSpace

namespace Shear

open Insertion.Radial

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ B h t r : ℝ} {n : ℕ}

/-- Radial state of a stress split at the origin. -/
def splitState (G : ScalarStressKernel 2 (Fin 2)) (Δ B h : ℝ) (A : Tensor) : Space G Δ :=
  if h₀ : 0 < h ∧ h < 1 then
    combine (face h₀.1 h₀.2) (coefficient Δ B h A) (vector G Δ)
  else 0

def stressState (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor) : Space G Δ :=
  limUnder (𝓝[>] 0) fun h => splitState G Δ B h A

theorem inner_splitState (hc : G.IsConformal (fun _ => Δ))
    (hh : 0 < h) (hh' : h < 1) (ht : 0 < t) (ht' : t < 1) (A D : Tensor) (B : ℝ) :
    ⟪splitState G Δ B h A, splitState G Δ B t D⟫ = profile G Δ B A D (t * h) := by
  rw [splitState, splitState, dite_eq_left (And.intro hh hh'), dite_eq_left (And.intro ht ht'),
    inner_combine, ← product_face hc hh hh' ht ht' A D B]
  simp only [product, inner_vector hc]

theorem splitState_norm_sub (hc : G.IsConformal (fun _ => Δ))
    (hh : 0 < h) (hh' : h < 1) (ht : 0 < t) (ht' : t < 1) (A : Tensor) (B : ℝ) :
    ‖splitState G Δ B h A - splitState G Δ B t A‖ ^ 2 = difference G Δ B A h t := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_splitState hc hh hh' hh hh', inner_splitState hc hh hh' ht ht',
    inner_splitState hc ht ht' ht ht', difference, sq, sq]
  ring

theorem strong_split (hc : G.IsConformal (fun _ => Δ)) (A : Tensor)
    (hp : ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun h => splitState G Δ B h A) (𝓝[>] 0) (𝓝 (stressState G Δ B A)) := by
  apply tendsto_nhds_limUnder
  apply cauchy_map_iff_exists_tendsto.mp
  refine cauchy_map_iff.mpr ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  have hd := (tendsto_difference one_pos A hp).sqrt
  rw [Real.sqrt_zero] at hd
  have hu : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 :=
    (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one))
  refine hd.congr' ?_
  filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually hu] with p hx hy
  rw [one_mul, one_mul, ← splitState_norm_sub hc hx.1 hx.2 hy.1 hy.2,
    Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

theorem strong_of_scaling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ) (A : Tensor) (B : ℝ) :
    Tendsto (fun h => splitState (magneticExtension K) Δ B h A)
      (𝓝[>] 0) (𝓝 (stressState (magneticExtension K) Δ B A)) := by
  have hc := magneticExtension_conformal hν hS hs
  exact strong_split hc A (profile_of_scaling hν hS hs hc
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) A B)

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
