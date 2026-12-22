module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
import OSReconstruction.Wightman.SchwartzTensorProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Nonnegative Schwartz cutoffs preserve strict negativity of the fourth
cumulant once the support is sufficiently large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology

variable {μ : FieldLaw 2} {S : MomentFamily 2}

/-- Continuity in every slot follows from the joint moment distribution,
even when the supports of the individual tests intersect. -/
theorem continuous_component_moment (hm : RepresentsMoments μ S) (i : Fin 2) (n : ℕ) :
    Continuous (fun f : Fin n → RealTest => mixedMoment μ (fun j => componentTest i (f j))) := by
  let u := fun (f : Fin n → RealTest) (j : Fin n) => JointField.complexify (f j)
  have hu : Continuous u := continuous_pi fun j =>
    JointField.complexify.continuous.comp (continuous_apply j)
  refine (Complex.continuous_re.comp ((S n (fun _ => i)).continuous.comp
    (SchwartzMap.productTensor_continuous.comp hu))).congr ?_
  intro f
  obtain ⟨_, t, ht, he⟩ := hm n (fun _ => i) f
  have heq : t = SchwartzMap.productTensor (u f) := by
    apply SchwartzMap.ext
    intro x
    rw [ht, Complex.ofReal_prod, SchwartzMap.productTensor_apply]
    rfl
  change (S n (fun _ => i) (SchwartzMap.productTensor (u f))).re = _
  rw [← heq, he]
  rfl

/-- Joint continuity allows all four tests to be truncated at once. -/
theorem continuous_fourthCumulant (hm : RepresentsMoments μ S) (i : Fin 2) :
    Continuous (fourthCumulant μ (EuclideanSpace.single i 1)) := by
  have hp (a b : Fin 4) : Continuous (fun f : Fin 4 → RealTest =>
      ∫ ω, ω (componentTest i (f a)) * ω (componentTest i (f b)) ∂μ.toMeasure) := by
    have h := (continuous_component_moment hm i 2).comp
      (continuous_pi (fun j : Fin 2 =>
        continuous_apply (A := fun _ : Fin 4 => RealTest) (![a,b] j)))
    simpa only [Function.comp_def, mixedMoment, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  exact (continuous_component_moment hm i 4).sub
    ((((hp 0 1).mul (hp 2 3)).add ((hp 0 2).mul (hp 1 3))).add ((hp 0 3).mul (hp 1 2)))

/-- A strictly negative repeated test can be chosen compactly supported
without giving up nonnegativity. -/
theorem exists_compact (hm : RepresentsMoments μ S) (i : Fin 2)
    (h₀ : ∃ f : RealTest, f ≠ 0 ∧ (∀ x, 0 ≤ f x) ∧
      fourthCumulant μ (EuclideanSpace.single i 1) (fun _ => f) < 0) :
    ∃ f : RealTest, (∀ x, 0 ≤ f x) ∧ HasCompactSupport ⇑f ∧
      fourthCumulant μ (EuclideanSpace.single i 1) (fun _ => f) < 0 := by
  obtain ⟨f, _, hf, hneg⟩ := h₀
  let b : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩
  have ht := (SchwartzMap.tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hc : Continuous (fun g : RealTest =>
      fourthCumulant μ (EuclideanSpace.single i 1) (fun _ => g)) :=
    (continuous_fourthCumulant hm i).comp (continuous_pi fun _ => continuous_id)
  have h := ((hc.tendsto f).comp ht).eventually (gt_mem_nhds hneg)
  obtain ⟨ε, hε, hκ⟩ := (eventually_mem_nhdsWithin.and h).exists
  have hb : HasCompactSupport (fun x => b (ε • x)) := b.hasCompactSupport.comp_smul hε
  have he := SchwartzMap.smulLeftCLM_apply
    (hb.hasTemperateGrowth (b.contDiff.comp (contDiff_const_smul ε))) f
  refine ⟨SchwartzMap.smulLeftCLM ℝ (fun x => b (ε • x)) f, ?_, ?_, hκ⟩
  · rw [he]
    exact fun x => mul_nonneg (b.nonneg' _) (hf x)
  · rw [he]
    exact hb.smul_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact
end
