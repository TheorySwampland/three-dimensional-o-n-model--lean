module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Result

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff

open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion

/-! Remove all magnetic collision cutoffs at fixed center radius.
Only the signed error from deleting a neighborhood of the stress
center is needed to recover the full contact functional. -/

open Radial
open Scaling.Collision (powerKernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {r : ℝ}

variable {A : Point 2 → Tensor} {f : Fin n → SpinTest 2} {T : Insertion}

/-- The test after excluding the center. Magnetic windows may overlap. -/
def exteriorDensity (G : ScalarStressKernel 2 (Fin 2)) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (j : ℕ) (p : Point 2 × Config 2 n) : ℝ :=
  centerMask n j (Fin.cons p.1 p.2) * spinTestDensity f (fun x l y =>
    G (n+1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)) p

theorem center_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (j : ℕ) :
    Integrable (exteriorDensity G f A j) ∧
      Tendsto (fun t => ∫ p : Point 2 × Config 2 n, centerMask n j (Fin.cons p.1 p.2) *
        splitDensity G Δ B f A t p) (𝓝[>] 0) (𝓝 (∫ p, exteriorDensity G f A j p)) := by
  obtain ⟨b, hi, _, hb⟩ := center_dominator hν hS h hG hc (profiles_of_splitting hs) hf hA j
  have hm := (centerMask_smooth n j).continuous
  let F := fun t (p : Point 2 × Config 2 n) => centerMask n j (Fin.cons p.1 p.2) *
    splitDensity G Δ B f A t p
  have hf' : ∀ᶠ t in 𝓝[>] 0, AEStronglyMeasurable (F t) volume := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (split_mul_integrable (splitDensity_integrable h.moments h.primary hG hf hA ht)
      hm (centerMask_mem_Icc _ _)).aestronglyMeasurable
  have hlim : ∀ᵐ p, Tendsto (fun t => F t p) (𝓝[>] 0) (𝓝 (exteriorDensity G f A j p)) := by
    filter_upwards [ae_test_limit (ae_injective_cons n) hs f hA] with p hp
    exact hp.const_mul _
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence b hf' hb hi hlim⟩
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (hf'.and hb))
  have hv := hu.comp (tendsto_add_atTop_nat N)
  have hm' (k : ℕ) := (hN (k + N) (Nat.le_add_left N k)).1
  have hb' (k : ℕ) := (hN (k + N) (Nat.le_add_left N k)).2
  have ht : ∀ᵐ p, Tendsto (fun k => F (u (k + N)) p) atTop
      (𝓝 (exteriorDensity G f A j p)) := hlim.mono fun _ hp => hp.comp hv
  exact ⟨aestronglyMeasurable_of_tendsto_ae _ hm' ht,
    hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral hb' ht⟩

/-- Sending the center exclusion to zero reads the original insertion.
This applies to overlapping magnetic windows. -/
theorem center_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (hi : IsStressInsertion G Δ B T) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hA : IsWindow A) (ht : SplitTail G Δ B f A (centerMask n)) :
    Tendsto (fun j => ∫ p, exteriorDensity G f A j p) atTop (𝓝 (T n f A)) := by
  obtain ⟨hint, hlim⟩ := hi.limit n f hf A hA
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht (ε/2) (half_pos hε)] with j hj
  have hl := (center_limit hν hS h hG hc hs hf hA j).2
  rw [dist_comm, Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine le_of_tendsto (hlim.sub hl).abs ?_
  filter_upwards [hint, hj] with t hi' he
  have hm := split_mul_integrable hi' (centerMask_smooth n j).continuous
    (centerMask_mem_Icc _ _)
  unfold splitDensity at he ⊢
  rw [← integral_sub hi' hm]
  simpa only [sub_mul, one_mul] using he.le

end Insertion

/-- A signed tail near the stress center, without a magnetic-magnetic cutoff. -/
def HasCenterTail (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ A : Point 2 → Tensor, IsWindow A → SplitTail G Δ B f A (centerMask n)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

theorem HasCenterTail.splitTail (ht : HasCenterTail G Δ B)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B) :
    HasSplitTail G Δ B := by
  intro n f hf A hA
  have hband := Insertion.splitBand hν hS h hG hc hs hf hA
  have hi : ∀ᶠ t in 𝓝[>] 0, Integrable (splitDensity G Δ B f A t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact splitDensity_integrable h.moments h.primary hG hf hA ht
  obtain ⟨r, _, hcut, htail⟩ := hband.exists_joint (ht n f hf A hA) hi
  exact ⟨_, hcut, htail⟩

theorem HasCenterTail.insertion (ht : HasCenterTail G Δ B)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B) :
    IsStressInsertion G Δ B (magneticInsertion K Δ B) :=
  (ht.splitTail hν hS h hG hc hs).magneticInsertion h.moments h.primary hG hc hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
