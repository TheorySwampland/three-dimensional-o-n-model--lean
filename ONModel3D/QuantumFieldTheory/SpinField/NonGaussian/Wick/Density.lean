module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Reduced
import OSReconstruction.SCV.IdentityTheorem
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analyticity of the separated joint moments

Use the Euclidean charts glued in the joint reconstruction. Every distinct
configuration is in their domain, even when two time coordinates agree.
The density is only used against products avoiding the coincidence locus.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Critical Critical.Reconstruction Critical.Vacuum

variable {N : ℕ+} {k : ℕ} {μ : FieldLaw N} {S : MomentFamily N} {D : Reduced N}

/-- Restrict the glued holomorphic function to its real slice. The gluing
moves the component labels along with the test arguments. -/
theorem realSection_analytic (h : Coherent D) (l : Fin (k+1) → Fin N) :
    AnalyticOnNhd ℝ (realSection D l) {x | Function.Injective x} := by
  intro x hx
  have hmem : SCV.realToComplexProduct x ∈ osiiEuclideanComplexDomain 2 k := by
    apply (osiiEuclideanComplexDomain_realToComplex_iff x).mpr
    rintro ⟨i, j, hij, he⟩
    exact hij (hx he)
  have ha := analyticAt_of_differentiableOn_product isOpen_osiiEuclideanComplexDomain
    (h.glued_holomorphic l) hmem
  have he : AnalyticAt ℝ SCV.realToComplexProduct x := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    exact (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j : Point 2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Config 2 (k+1) →L[ℝ] Point 2))).analyticAt x
  rw [show realSection D l = gluedKernel D l ∘ SCV.realToComplexProduct from
    funext (realSection_glued D l)]
  exact ha.restrictScalars.comp he

/-- A tensor with disjoint closed supports is a flat test. Its support
stays in the common domain of the real Euclidean charts. -/
private theorem separated_tensor {n : ℕ} (f : Fin n → RealTest)
    (hc : ∀ i, HasCompactSupport ⇑(f i))
    (hd : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (t : Test 2 n) (ht : ∀ x, t x = (∏ i, f i (x i) : ℝ)) :
    VanishesOnDiagonal t ∧ HasCompactSupport ⇑t ∧ tsupport ⇑t ⊆ (CoincidenceLocus 2 n)ᶜ := by
  have hbox := isCompact_univ_pi (fun i => hc i)
  have hs : tsupport ⇑t ⊆ Set.univ.pi (fun i => tsupport ⇑(f i)) := by
    refine closure_minimal ?_ hbox.isClosed
    intro x hx i _
    apply subset_tsupport
    intro hi
    apply hx
    rw [ht, Finset.prod_eq_zero (Finset.mem_univ i) hi, Complex.ofReal_zero]
  have hsep : tsupport ⇑t ⊆ (CoincidenceLocus 2 n)ᶜ := by
    rintro x hx ⟨i, j, hij, he⟩
    exact Set.disjoint_left.mp (hd hij) (hs hx i trivial) (he.symm ▸ hs hx j trivial)
  refine ⟨?_, hbox.of_isClosed_subset (isClosed_tsupport _) hs, hsep⟩
  intro m x hx
  exact Function.notMem_support.mp fun h => hsep (support_iteratedFDeriv_subset m h) hx

/-- Evaluation of any separated component word in the original field law.
The nonzero gap count covers, in particular, orders two and four. -/
theorem moment_integral_of_separated [NeZero k] (hm : RepresentsMoments μ S)
    (hos : IsOSMultiplet S) (he : D.OrderedRecovery S)
    (l : Fin (k+1) → Fin N) (f : Fin (k+1) → RealTest)
    (hc : ∀ i, HasCompactSupport ⇑(f i))
    (hd : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) :
    Integrable (fun x => realSection D l x * ∏ i, (f i (x i) : ℂ)) ∧
    (mixedMoment μ (fun i => componentTest (l i) (f i)) : ℂ) =
      ∫ x, realSection D l x * ∏ i, (f i (x i) : ℂ) := by
  obtain ⟨_, t, ht, hmt⟩ := hm (k+1) l f
  obtain ⟨hv, hct, hs⟩ := separated_tensor f hc hd t ht
  have ht' (x : Config 2 (k+1)) : t x = ∏ i, (f i (x i) : ℂ) := by
    rw [ht, Complex.ofReal_prod]
  simp_rw [← ht']
  exact ⟨SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
    isClosed_CoincidenceLocus.isOpen_compl ((coherent_of_ordered hos he).realSection_continuous l)
    (ψ := t) ⟨hct, hs⟩, hmt.symm.trans (realSection_many hos he l ⟨t, hv⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end
