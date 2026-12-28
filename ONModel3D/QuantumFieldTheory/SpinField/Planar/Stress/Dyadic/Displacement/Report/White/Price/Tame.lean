module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Major
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Uniform exponential growth and differentiation under white noise
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

structure Tame (K : Set ℝ) (F : ℝ → Table I → ℝ) : Prop where
  measurable : ∀ t ∈ K, Measurable (F t)
  bound : ∃ a : ℝ, 0 ≤ a ∧ ∀ t ∈ K, ∀ z, |F t z| ≤ major a z

namespace Tame

theorem integrable (hf : Tame K F) (ht : t ∈ K) : Integrable (F t) (law I) := by
  obtain ⟨a,ha,h⟩ := hf.bound
  exact (major_integrable I ha).mono' (hf.measurable t ht).aestronglyMeasurable
    (.of_forall fun z => (Real.norm_eq_abs _).le.trans (h t ht z))

theorem add (hf : Tame K F) (hg : Tame K G) :
    Tame K (fun t z => F t z + G t z) := by
  obtain ⟨a,ha,hf'⟩ := hf.bound
  obtain ⟨b,hb,hg'⟩ := hg.bound
  refine ⟨fun t ht => (hf.measurable t ht).add (hg.measurable t ht),
    2+max a b,by positivity,fun t ht z => ?_⟩
  refine (abs_add_le _ _).trans ((add_le_add
    ((hf' t ht z).trans (major_mono (le_max_left a b) z))
    ((hg' t ht z).trans (major_mono (le_max_right a b) z))).trans ?_)
  rw [← two_mul,← major_mul]
  exact mul_le_mul_of_nonneg_right (major_lower (by norm_num) z) (Real.exp_pos _).le

theorem neg (hf : Tame K F) : Tame K (fun t z => -F t z) := by
  obtain ⟨a,ha,hf'⟩ := hf.bound
  exact ⟨fun t ht => (hf.measurable t ht).neg,a,ha,
    fun _ ht z => (abs_neg _).trans_le (hf' _ ht z)⟩

theorem sub (hf : Tame K F) (hg : Tame K G) :
    Tame K (fun t z => F t z - G t z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Tame K F) (hg : Tame K G) :
    Tame K (fun t z => F t z * G t z) := by
  obtain ⟨a,ha,hf'⟩ := hf.bound
  obtain ⟨b,hb,hg'⟩ := hg.bound
  refine ⟨fun t ht => (hf.measurable t ht).mul (hg.measurable t ht),
    a+b,add_nonneg ha hb,fun t ht z => ?_⟩
  rw [abs_mul,← major_mul]
  exact mul_le_mul (hf' _ ht _) (hg' _ ht _) (abs_nonneg _) (Real.exp_pos _).le

theorem const (K : Set ℝ) (a : ℝ) : Tame K (fun _ (_ : Table I) => a) :=
  ⟨fun _ _ => measurable_const,|a|,abs_nonneg _,fun _ _ z => major_lower (abs_nonneg _) z⟩

theorem scalar {f : ℝ → ℝ} (hK : IsCompact K) (hf : ContinuousOn f K) :
    Tame K (fun t (_ : Table I) => f t) := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨fun _ _ => measurable_const,|a|,abs_nonneg _,fun t ht z => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (ha t ht).trans ((le_abs_self a).trans (major_lower (abs_nonneg _) z))

theorem coord (K : Set ℝ) (i : I) : Tame K (fun _ (z : Table I) => z i) := by
  refine ⟨fun _ _ => measurable_pi_apply _,1,zero_le_one,fun _ _ z => ?_⟩
  rw [← Real.norm_eq_abs,major,one_mul]
  exact (norm_le_pi_norm z i).trans
    ((le_add_of_nonneg_left zero_le_one).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)))

theorem pow (hf : Tame K F) (n : ℕ) :
    Tame K (fun t z => F t z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (I := I) K 1)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem sum {J : Type} (s : Finset J) (f : J → ℝ → Table I → ℝ)
    (hf : ∀ i ∈ s, Tame K (f i)) : Tame K (fun t z => ∑ i ∈ s, f i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (I := I) K 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      hf j (Finset.mem_insert_of_mem hj))

theorem derivative (hf : Tame K F) (hg : Tame K G)
    (hK : K ∈ 𝓝 t) (hd : ∀ s ∈ K, ∀ z, HasDerivAt (fun u => F u z) (G s z) s) :
    HasDerivAt (fun s => ∫ z, F s z ∂law I) (∫ z, G t z ∂law I) t := by
  obtain ⟨a,ha,h⟩ := hg.bound
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := major a) hK
    (Eventually.mono hK fun s hs => (hf.measurable s hs).aestronglyMeasurable)
    (hf.integrable (mem_of_mem_nhds hK))
    (hg.measurable _ (mem_of_mem_nhds hK)).aestronglyMeasurable
    (.of_forall fun z s hs => (Real.norm_eq_abs _).le.trans (h s hs z))
    (major_integrable I ha) (.of_forall fun z s hs => hd s hs z)).2

end Tame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
