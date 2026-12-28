module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Result

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff


open Insertion.Small

/-! The original signed center tail suffices for the overlapping magnetic
test argument, including the two-window power with one logarithm. -/

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {T : Insertion}

theorem HasCenterTail.wardSmall (ht : HasCenterTail G Δ B)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (hi : IsStressInsertion G Δ B T) : WardSmallInsertion Δ T := by
  intro n f hf v hv i j hij R _hR
  obtain ⟨C,hC,hb⟩ := entry_bound hν hS h hG hc hs n
  obtain ⟨A,hA,ha⟩ := center_bound hc hC hb hv
  obtain ⟨D,hD,hd⟩ := pair_estimate hc (by linarith [h.lower]) h.upper hv hA ha hf hij R
  refine ⟨D,hD,?_⟩
  have hnear : ∀ᶠ d in 𝓝[>] (0:ℝ), d < 1/4 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hnear] with d hd₀ hd₁
  intro x g u hg hu
  have hf' := compact_tests_update (compact_tests_update hf i hg.compact) j hu.compact
  have hw := strain_isWindow hv
  have hlim := Insertion.center_tendsto hν hS h hG hc hs hi hf' hw (ht n _ hf' _ hw)
  exact le_of_tendsto hlim.abs (Eventually.of_forall fun k =>
    hd d hd₀ (by linarith) x g u hg hu k (Insertion.center_limit hν hS h hG hc hs hf' hw k).1)

theorem HasCenterTail.ward (ht : HasCenterTail G Δ B)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (hi : IsStressInsertion G Δ B T) (ha : WardFlux.AffineLimit G K Δ) : Ward μ Δ T :=
  ward_of_model_affine_limit hν hS h hG hc hs (hs.bound hc) hi ht.strainTail ha
    (ht.wardSmall hν hS h hG hc hs hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
