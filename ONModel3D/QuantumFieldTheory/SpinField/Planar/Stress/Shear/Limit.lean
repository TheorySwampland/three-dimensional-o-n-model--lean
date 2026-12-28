module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-! Uniform point splitting of one tensor against arbitrary separated
magnetic spectators. The sole small-width bound is on the normalized
scalar fourth moment measured in one shear direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Geometry Insertion.Radial MeasureTheory Scaling NonGaussian
open QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ : ℝ}

theorem profile_subpower (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hb : Subpower (shearSquare P Δ)) (A : Tensor) (B : ℝ) :
    Subpower (fun r => profile G Δ B A A (r ^ 2)) := by
  intro ε hε
  have ht := (hb ε hε).const_mul (faceConstant Δ B A ^ 2 * 2)
  rw [mul_zero] at ht
  have hu : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hu] with r hr using
      mul_nonneg (Real.rpow_nonneg hr.1.le _) (profile_nonneg hc A B hr.1 hr.2)
  · filter_upwards [hu] with r hr
    rw [mul_left_comm (faceConstant Δ B A ^ 2 * 2)]
    exact mul_le_mul_of_nonneg_left (profile_le hc hm hr.1 hr.2 A B)
      (Real.rpow_nonneg hr.1.le _)

theorem profile_limit (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hb : Subpower (shearSquare P Δ)) (A : Tensor) (B : ℝ) :
    ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c) :=
  limit_profile hc A B (profile_subpower hc hm hb A B)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {n : ℕ}

/-- The distinguished stress at the head is computed solely from the
given magnetic correlations. No other stress insertion is included. -/
def single (K : Kernel 2) (Δ B : ℝ) (A : Tensor) (l : Fin n → Fin 2)
    (p : Point 2 × Config 2 n) : ℝ :=
  limUnder (𝓝[>] 0) fun r => splitStress (magneticExtension K) Δ B r A p.1 (.inl ∘ l) p.2

theorem uniform_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Subpower (shearSquare (K 4) Δ)) (A : Tensor) (B : ℝ) (l : Fin n → Fin 2)
    {L : Set (Point 2 × Config 2 n)} (hL : IsCompact L)
    (hd : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2)) :
    TendstoUniformlyOn (fun r (p : Point 2 × Config 2 n) =>
      splitStress (magneticExtension K) Δ B r A p.1 (.inl ∘ l) p.2)
      (single K Δ B A l) (𝓝[>] 0) L := by
  have hc := magneticExtension_conformal hν hS h
  exact uniform_split hc A
    (profile_limit hc (fun u x _ => congrFun (magneticExtension_spin K 4 u) x) hb A B)
    l hL hd

private theorem at_singleton {X : Type} {x : X}
    {F : ℝ → X → ℝ} {f : X → ℝ}
    (hu : TendstoUniformlyOn F f (𝓝[>] 0) {x}) :
    Tendsto (fun r => F r x) (𝓝[>] 0) (𝓝 (f x)) :=
  hu.tendsto_at (Set.mem_singleton x)

theorem tendsto_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Subpower (shearSquare (K 4) Δ)) (A : Tensor) (B : ℝ) (l : Fin n → Fin 2)
    {p : Point 2 × Config 2 n} (hd : Function.Injective (Fin.cons p.1 p.2)) :
    Tendsto (fun r => splitStress (magneticExtension K) Δ B r A p.1 (.inl ∘ l) p.2)
      (𝓝[>] 0) (𝓝 (single K Δ B A l p)) := by
  have hpair : ∀ q ∈ ({p} : Set (Point 2 × Config 2 n)), Function.Injective (Fin.cons q.1 q.2) := by
    rintro q hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    exact hd
  exact at_singleton (uniform_single hν hS h hb A B l isCompact_singleton hpair)

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
