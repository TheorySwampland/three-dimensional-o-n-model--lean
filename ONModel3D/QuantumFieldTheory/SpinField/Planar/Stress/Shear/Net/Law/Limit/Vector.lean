module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Map
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Joint weak convergence for moving linear measurements. The
absolute first-moment error controls every bounded Lipschitz test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

variable {I : Type} [Fintype I] {μ : FieldLaw 2} {X : ℕ → FieldLaw 2}

def vector (l : I → Fin 2) (f : I → RealTest) (ω : Field 2) (i : I) :=
  ω (componentTest (l i) (f i))

omit [Fintype I] in
theorem continuous_vector (l : I → Fin 2) (f : I → RealTest) : Continuous (vector l f) :=
  continuous_pi fun _ => continuous_eval_const _

def project (μ : FieldLaw 2) (l : I → Fin 2) (f : I → RealTest) :
    ProbabilityMeasure (I → ℝ) :=
  μ.map (vector l f)

theorem project_integral (l : I → Fin 2) (f : I → RealTest)
    {F : (I → ℝ) → ℝ} (hF : Continuous F) :
    (∫ y, F y ∂(project μ l f).toMeasure) = ∫ ω, F (vector l f ω) ∂μ.toMeasure :=
  integral_map (continuous_vector l f).measurable.aemeasurable hF.aestronglyMeasurable

private theorem dist_bound (hm : RegularLaw μ) (l : I → Fin 2) (f g : I → RealTest)
    {F : (I → ℝ) → ℝ} (hF : ∃ C : ℝ, ∀ x y, dist (F x) (F y) ≤ C)
    {L : NNReal} (hL : LipschitzWith L F) :
    ‖(∫ y, F y ∂(project μ l g).toMeasure) - ∫ y, F y ∂(project μ l f).toMeasure‖ ≤
      L * ∑ i, ∫ ω, |ω (componentTest (l i) (g i)) - ω (componentTest (l i) (f i))|
        ∂μ.toMeasure := by
  obtain ⟨C,hC⟩ := hF
  let A (i : I) (ω : Field 2) := |vector l g ω i - vector l f ω i|
  have hi (i) : Integrable (A i) μ.toMeasure := by
    have hv (q : I → RealTest) : Integrable (fun ω => vector l q ω i) μ.toMeasure := by
      simpa only [vector,pow_one] using integrable_power hm.products
        (componentTest (l i) (q i)) 1
    exact ((hv g).sub (hv f)).abs
  have hj (q : I → RealTest) : Integrable (fun ω => F (vector l q ω)) μ.toMeasure :=
    (BoundedContinuousFunction.mkOfBound
      ⟨_,hL.continuous.comp (continuous_vector l q)⟩ C (fun _ _ => hC _ _)).integrable _
  rw [project_integral _ _ hL.continuous,project_integral _ _ hL.continuous,
    ← integral_sub (hj g) (hj f)]
  change _ ≤ (L:ℝ) * ∑ i, ∫ ω, A i ω ∂μ.toMeasure
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((hj g).sub (hj f)).norm ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) ?_)
  intro ω
  dsimp only
  rw [← dist_eq_norm]
  refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg (s := Finset.univ) (f := fun i => A i ω)
      (fun _ _ => abs_nonneg _))]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i => A i ω)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem weak (hm : ∀ n, RegularLaw (X n)) (hl : HasFieldLimit atTop X μ)
    (l : I → Fin 2) {g : ℕ → I → RealTest} {f : I → RealTest}
    (hg : ∀ i, Motion (fun n => g n i) (f i)) :
    Tendsto (fun n => project (X n) l (g n)) atTop (𝓝 (project μ l f)) := by
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl.1
    (continuous_vector l f)
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun F hb ⟨L,hL⟩ => ?_
  have ht := tendsto_iff_forall_lipschitz_integral_tendsto.mp hp F hb ⟨_,hL⟩
  have he := (tendsto_finsetSum Finset.univ fun i _ =>
    (hg i).error hm hl (l i)).const_mul (L:ℝ)
  simp only [Finset.sum_const_zero,mul_zero] at he
  have hd := squeeze_zero_norm (fun n => dist_bound (hm n) l f (g n) hb hL) he
  have h := hd.add ht
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel _ _

/-- Common exponential controls are imposed only on the tail. -/
structure Joint (p : ℕ → ProbabilityMeasure (I → ℝ)) (q : ProbabilityMeasure (I → ℝ)) :
    Prop where
  weak : Tendsto p atTop (𝓝 q)
  bounded : ∃ c B : ℝ, 0 < c ∧ 1 ≤ B ∧
    (∀ i, Controlled q c B (fun x => x i)) ∧
    ∀ᶠ j in atTop, ∀ i, Controlled (p j) c B (fun x => x i)

theorem project_preserving (μ : FieldLaw 2) (l : I → Fin 2) (f : I → RealTest) :
    MeasurePreserving (vector l f) μ.toMeasure (project μ l f).toMeasure :=
  ⟨(continuous_vector _ _).measurable,rfl⟩

private theorem project_control {l : I → Fin 2} {f : I → RealTest}
    {i : I} {B C : ℝ} (hB : |B| ≤ C)
    (hc : Controlled μ (Signal.rate B) (max 2 B) (fun ω => ω (componentTest (l i) (f i)))) :
    Controlled (project μ l f) (Signal.rate C) (max 2 C) (fun x => x i) := by
  refine controlled_of_preserving (project_preserving μ l f) (measurable_pi_apply i) ?_
  exact hc.weaken (Signal.rate_pos _).le
    (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hB.trans (le_abs_self _))) zero_le_two))
    (max_le_max le_rfl ((le_abs_self _).trans hB))

theorem joint (hm : ∀ n, RegularLaw (X n)) (hl : HasFieldLimit atTop X μ)
    (l : I → Fin 2) {g : ℕ → I → RealTest} {f : I → RealTest}
    (hg : ∀ i, Motion (fun n => g n i) (f i)) :
    Joint (fun n => project (X n) l (g n)) (project μ l f) := by
  choose B hB using fun i => (hg i).controlled hm hl
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i => |B i|)
  refine ⟨weak hm hl l hg,Signal.rate C,max 2 C,Signal.rate_pos _,
    one_le_two.trans (le_max_left ..),fun i =>
      project_control (hC i) (hB i (l i)).1,eventually_all.mpr fun i => ?_⟩
  filter_upwards [(hB i (l i)).2] with n hn
  exact project_control (hC i) hn

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
