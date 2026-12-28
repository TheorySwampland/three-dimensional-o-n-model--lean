module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Tail

/-! One stress against magnetic windows with the center deleted. Only the
pure magnetic limiting kernel is needed at this stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {n : ℕ} {x : Point 2} {y : Config 2 (n+1)} {u v : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

variable {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

/-- One stress insertion on separated magnetic measurements. -/
def sectionDensity (K₀ : Kernel 2) (Δ B : ℝ) (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (j : ℕ) (p : Point 2 × Config 2 n) : ℝ :=
  centerMask n j (Fin.cons p.1 p.2) *
    spinTestDensity f (fun x l y => Shear.single K₀ Δ B (A x) l (x,y)) p

theorem magnetic_section (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (j : ℕ) :
    Integrable (sectionDensity K₀ Δ B f A j) ∧
    Tendsto (fun t => ∫ p : Point 2 × Config 2 n, centerMask n j (Fin.cons p.1 p.2) *
      splitDensity (magneticExtension K₀) Δ B f A t p) (𝓝[>] 0)
      (𝓝 (∫ p, sectionDensity K₀ Δ B f A j p)) := by
  have hc := magneticExtension_conformal hν hS h
  have hp : ProfilesConverge (magneticExtension K₀) Δ B :=
    fun D _ => Shear.profile_of_scaling hν hS h hc (magnetic_compat K₀ 4) D B
  obtain ⟨b,hi,_,hb⟩ := center_dominator hν hS h (magnetic_compat K₀) hc hp hf hA j
  let F (t : ℝ) (p : Point 2 × Config 2 n) :=
    centerMask n j (Fin.cons p.1 p.2) * splitDensity (magneticExtension K₀) Δ B f A t p
  have hm : ∀ᶠ t in 𝓝[>] 0, AEStronglyMeasurable (F t) volume := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (split_mul_integrable
      (splitDensity_integrable h.moments h.primary (magnetic_compat K₀) hf hA ht)
      (centerMask_smooth n j).continuous (centerMask_mem_Icc _ _)).aestronglyMeasurable
  have ht : ∀ᵐ p, Tendsto (fun t => F t p) (𝓝[>] 0)
      (𝓝 (sectionDensity K₀ Δ B f A j p)) := by
    filter_upwards [ae_injective_cons n] with p hd
    unfold F sectionDensity splitDensity spinTestDensity
    exact (tendsto_finsetSum _ fun l _ =>
      (Shear.single_of_scaling hν hS h (A p.1) B l hd).mul_const _).const_mul _
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence b hm hb hi ht⟩
  obtain ⟨r, hr⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.eventually (hm.and hb))
  have hu := hr.comp (tendsto_add_atTop_nat N)
  have ht' : ∀ᵐ p, Tendsto (fun k => F (r (k+N)) p) atTop
      (𝓝 (sectionDensity K₀ Δ B f A j p)) := ht.mono fun _ hlim => hlim.comp hu
  exact ⟨aestronglyMeasurable_of_tendsto_ae _ (fun k => (hN (k+N) (Nat.le_add_left N k)).1) ht',
    hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral
      (fun k => (hN (k+N) (Nat.le_add_left N k)).2) ht'⟩

theorem magnetic_approx (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ t in 𝓝[>] 0,
      dist (∫ p, splitDensity (magneticExtension K₀) Δ B f A t p)
        (∫ p, sectionDensity K₀ Δ B f A j p) < ε := by
  filter_upwards [magnetic_centerTail hν hS h B n f hf A hA (ε/2) (half_pos hε)] with j hj
  have hl := (magnetic_section hν hS h B hf hA j).2
  filter_upwards [self_mem_nhdsWithin, hj, Metric.tendsto_nhds.mp hl (ε/2) (half_pos hε)]
    with t ht he hd
  have hi := splitDensity_integrable (B := B) h.moments h.primary (magnetic_compat K₀) hf hA ht
  have hm := split_mul_integrable hi (centerMask_smooth n j).continuous (centerMask_mem_Icc _ _)
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add ?_ hd).trans_eq (add_halves ε))
  rw [Real.dist_eq, ← integral_sub hi hm]
  simpa only [sub_mul, one_mul] using he

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
