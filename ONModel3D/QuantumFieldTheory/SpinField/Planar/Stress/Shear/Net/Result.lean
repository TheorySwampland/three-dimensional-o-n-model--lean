module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Limit

/-! A two-window detector of nonzero ordinary response forces strict
positivity of the limiting magnetic shear square. The inequality is
quantitative and holds for every response, also for zero response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT Scaling QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ B D : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {hm : HasProducts μ}

section

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

include hν hS h

theorem Support.point_estimate (T : Support) (hm : HasProducts μ)
    {C A ε U : ℝ} (hA : 0 < A) (hU : 0 < U) (hε : 0 < ε)
    (ha : ∀ v ∈ Pair.domain T, Pair.weight Δ v ≤ A)
    (r : Spacing) (x : Point 2) (hx : x ∈ T.region)
    (hd : ∀ y ∈ T.left ∪ T.right, r.val < radius (y - x))
    (hv : ∀ v ∈ Pair.orbit T, ∀ k : Fin 3,
      ‖Positive.projection K Δ k v r.val‖ ≤ U * (Real.sqrt B + ε) * r.val ^ Positive.order k)
    (f g : RealTest) (hf : tsupport ⇑f ⊆ T.left) (hg : tsupport ⇑g ⊆ T.right)
    (hf' : (∫ y, |f y|) ≤ C) (hg' : (∫ y, |g y|) ≤ C) (k : Fin 3)
    (P : localSpace μ x r.val) (hs : Symmetry hm x f g k P) :
    ‖⟪(P : Space μ),probe hm f g 0⟫‖ ≤ C*C*A*U * (Real.sqrt B + ε) *
      (r.val ^ (3-k.val) * ‖P‖) := by
  have hr : 0 < r.val := r.property
  have hh := Pair.far T (r := r) (x := x) hd hf hg
  have hw (y) (hy : Pair.Supported f g y) :=
    ha _ (Pair.on_domain T hx hf hg hy)
  have hp (y) (hy : Pair.Supported f g y) (j : Fin 4) :=
    hv _ (Pair.on_orbit T (Pair.on_domain T hx hf hg hy) j) k
  have hr' : 0 ≤ U * (Real.sqrt B + ε) * r.val ^ Positive.order k :=
    mul_nonneg (mul_nonneg hU.le (add_nonneg (Real.sqrt_nonneg _) hε.le))
      (pow_nonneg hr.le _)
  refine (Pair.probe_le hν hS h hm P hh hs hf' hg' hA hr' hw hp).trans_eq ?_
  simp only [Positive.order, mul_assoc]

theorem Support.estimate (T : Support) (hm : HasProducts μ) {C : ℝ} (hC : 0 < C)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) : T.Estimate hm C B := by
  obtain ⟨A,hA,ha⟩ := Pair.weight_bound T Δ
  obtain ⟨U,hU,hu⟩ := Positive.projection_estimate hν hS h (Pair.orbit_compact T)
    (Pair.orbit_regular T) hb
  refine ⟨C*C*A*U, by positivity, fun ε hε => ?_⟩
  filter_upwards [self_mem_nhdsWithin, Pair.apart_small T, hu ε hε]
    with t ht hd hv x hx f g hf hg hf' hg' k P hP hs
  change 0 < t at ht
  exact T.point_estimate hν hS h hm hA hU hε ha ⟨t,ht⟩ x hx
    (hd x hx) hv f g hf hg hf' hg' k ⟨P,hP⟩ hs

theorem Detector.shear_upper (T : Detector hm D)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    ∃ L : ℝ, 0 < L ∧ |D| ≤ L * Real.sqrt B :=
  T.upper (T.toSupport.estimate hν hS h hm T.positive hb)

theorem Detector.shear_positive (T : Detector hm D) (hd : D ≠ 0) :
    0 < sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) :=
  T.shear_pos (T.toSupport.estimate hν hS h hm T.positive (square_tendsto hν hS h)) hd

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
