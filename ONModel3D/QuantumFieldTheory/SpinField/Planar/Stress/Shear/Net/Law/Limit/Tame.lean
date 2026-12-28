module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
public import NonzeroQFT.MomentTruncation
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.Category.LightProfinite.Sequence

/-! Continuous readings with all absolute moments locally bounded.
Both the law and the observable may move. This lets one include
posterior denominators before sampling the Gaussian report noise. -/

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

open TopologicalSpace

variable {A E : Type} [TopologicalSpace A] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]

structure Tame (P : A → ProbabilityMeasure E) (F : A → E → ℝ) : Prop where
  continuous : Continuous F.uncurry
  moment : ∀ s : Set A, IsCompact s → ∀ d : ℕ, ∃ B : ℝ, ∀ a ∈ s,
    Integrable (fun x => |F a x| ^ d) (P a).toMeasure ∧
      (∫ x, |F a x| ^ d ∂(P a).toMeasure) ≤ B

namespace Tame

variable {P : A → ProbabilityMeasure E} {F G H : A → E → ℝ}

theorem integrable (h : Tame P F) (a : A) : Integrable (F a) (P a).toMeasure := by
  have hm : Measurable (F a) :=
    (h.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  obtain ⟨_,hi⟩ := h.moment {a} isCompact_singleton 1
  have he := (hi a rfl).1
  simp only [pow_one] at he
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp he

omit [BorelSpace E] in
theorem parameter {f : A → ℝ} (P : A → ProbabilityMeasure E) (hf : Continuous f) :
    Tame P (fun a _ => f a) := by
  refine ⟨hf.comp continuous_fst,fun s hs d => ?_⟩
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨B^d,fun a ha => ⟨integrable_const _,?_⟩⟩
  rw [integral_const,probReal_univ,one_smul,← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB a ha) _

omit [BorelSpace E] in
theorem constant (P : A → ProbabilityMeasure E) (c : ℝ) : Tame P (fun _ _ => c) :=
  parameter P continuous_const

omit [BorelSpace E] in
theorem controlled {c B : ℝ} (hc : 0 < c) (hB : 1 ≤ B)
    (hf : Continuous F.uncurry) (h : ∀ a, Controlled (P a) c B (F a)) : Tame P F :=
  ⟨hf,fun _ _ d => ⟨momentCost c B d,fun a _ => (h a).abs_moment hc hB d⟩⟩

theorem dominated (hf : Tame P F) (hg : Continuous G.uncurry)
    (h : ∀ a x, |G a x| ≤ |F a x|) : Tame P G := by
  refine ⟨hg,fun s hs d => ?_⟩
  obtain ⟨B,hB⟩ := hf.moment s hs d
  refine ⟨B,fun a ha => ?_⟩
  have hm : Measurable (G a) := (hg.comp (continuous_const.prodMk continuous_id)).measurable
  have hb (x) := pow_le_pow_left₀ (abs_nonneg _) (h a x) d
  have hi := (hB a ha).1.mono_nonneg (hm.abs.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hb)
  exact ⟨hi,(integral_mono hi (hB a ha).1 hb).trans (hB a ha).2⟩

private theorem binary (hf : Tame P F) (hg : Tame P G) (hh : Continuous H.uncurry)
    (d m : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a x, |H a x|^d ≤ c * (|F a x|^m + |G a x|^m)) (s : Set A)
    (hs : IsCompact s) : ∃ B : ℝ, ∀ a ∈ s,
    Integrable (fun x => |H a x|^d) (P a).toMeasure ∧
      (∫ x, |H a x|^d ∂(P a).toMeasure) ≤ B := by
  obtain ⟨B,hB⟩ := hf.moment s hs m
  obtain ⟨C,hC⟩ := hg.moment s hs m
  refine ⟨c * (B+C),fun a ha => ?_⟩
  have hm : Measurable (H a) := (hh.comp (continuous_const.prodMk continuous_id)).measurable
  have hi := ((hB a ha).1.add (hC a ha).1).const_mul c
  have hj := hi.mono_nonneg (hm.abs.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall (h a))
  refine ⟨hj,(integral_mono hj hi (h a)).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add (hB a ha).1 (hC a ha).1]
  exact mul_le_mul_of_nonneg_left (add_le_add (hB a ha).2 (hC a ha).2) hc

theorem add (hf : Tame P F) (hg : Tame P G) : Tame P (fun a x => F a x + G a x) := by
  have hh := hf.continuous.add hg.continuous
  refine ⟨hh,fun s hs d => binary (H := fun a x => F a x + G a x) hf hg hh d d (by positivity : (0:ℝ) ≤ 2^d)
    (fun a x => ?_) s hs⟩
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) d).trans ?_
  have he : |F a x| + |G a x| ≤ 2 * max |F a x| |G a x| := by
    rw [two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  refine (pow_le_pow_left₀ (by positivity) he d).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases max_choice |F a x| |G a x| with h | h
  · rw [h]; exact le_add_of_nonneg_right (by positivity)
  · rw [h]; exact le_add_of_nonneg_left (by positivity)

theorem mul (hf : Tame P F) (hg : Tame P G) : Tame P (fun a x => F a x * G a x) := by
  have hh := hf.continuous.mul hg.continuous
  refine ⟨hh,fun s hs d => binary (H := fun a x => F a x * G a x) hf hg hh d (d*2) zero_le_one (fun a x => ?_) s hs⟩
  rw [one_mul,abs_mul,mul_pow,pow_mul,pow_mul]
  nlinarith only [sq_nonneg (|F a x|^d - |G a x|^d),sq_nonneg (|F a x|^d + |G a x|^d)]

theorem sub (hf : Tame P F) (hg : Tame P G) : Tame P (fun a x => F a x - G a x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((constant P (-1)).mul hg)

theorem abs (hf : Tame P F) : Tame P (fun a x => |F a x|) :=
  hf.dominated hf.continuous.abs (fun _ _ => (abs_abs _).le)

theorem pow (hf : Tame P F) (d : ℕ) : Tame P (fun a x => F a x ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using constant P 1
  | succ d ih => simpa only [pow_succ] using ih.mul hf

theorem sum {I : Type} {T : I → A → E → ℝ} (s : Finset I) (h : ∀ i, Tame P (T i)) :
    Tame P (fun a x => ∑ i ∈ s, T i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant P 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [PseudoMetrizableSpace A] [SecondCountableTopology E] [PseudoMetrizableSpace E]

theorem integral (hf : Tame P F) (hp : Continuous P) :
    Continuous (fun a => ∫ x, F a x ∂(P a).toMeasure) := by
  let Q (a : A) := (diracProba a).prod (P a)
  have hq : Continuous Q := ProbabilityMeasure.continuous_prod.comp
    (continuous_diracProba.prodMk hp)
  have he (a) : (Q a).toMeasure = (P a).toMeasure.map (Prod.mk a) := by
    rw [show (Q a).toMeasure = (Measure.dirac a).prod (P a).toMeasure by rfl,
      Measure.dirac_prod]
  have hm (a) (f : A × E → ℝ) (h : Continuous f) :
      (∫ x, f x ∂(Q a).toMeasure) = ∫ x, f (a,x) ∂(P a).toMeasure := by
    rw [he]
    exact integral_map (measurable_const.prodMk measurable_id).aemeasurable
      h.aestronglyMeasurable
  have ha (a) : (∫ x, F a x ∂(P a).toMeasure) =
      ∫ y, F.uncurry y ∂(Q a).toMeasure := (hm a _ hf.continuous).symm
  simp_rw [ha]
  refine continuous_iff_continuousAt.mpr fun a => tendsto_iff_seq_tendsto.mpr ?_
  intro u hu
  obtain ⟨C,hC⟩ := hf.moment _ hu.isCompact_insert_range 2
  have hb (b) (h : b ∈ insert a (Set.range u)) :
      Integrable (fun x => F.uncurry x ^ 2) (Q b).toMeasure ∧
        (∫ x, F.uncurry x ^ 2 ∂(Q b).toMeasure) ≤ C := by
    have hd := hC b h
    simp only [sq_abs] at hd
    have hc : Continuous (fun x => F.uncurry x ^ 2) := hf.continuous.pow 2
    rw [hm b _ hc,he]
    exact ⟨(integrable_map_measure hc.aestronglyMeasurable
      (measurable_const.prodMk measurable_id).aemeasurable).mpr hd.1,hd.2⟩
  exact NonzeroQFT.tendsto_integral_of_sq_bounds
    (hseq := fun n => hb (u n) (Set.mem_insert_of_mem _ (Set.mem_range_self n)))
    ((hq.tendsto a).comp hu) hf.continuous (hb a (Set.mem_insert _ _))

end Tame

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
