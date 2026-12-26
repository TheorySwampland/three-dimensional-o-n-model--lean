module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring

/-! Comparing second derivatives of functions restricted to a line.
Only the existence of a second derivative at the point of contact is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

open Set Filter Topology

/-- A differentiable function with second derivative `a` at zero. -/
def HasCurvature (F : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ t, HasDerivAt F (d t) t) ∧ HasDerivAt d a 0

variable {F G : ℝ → ℝ} {a b : ℝ}

theorem HasCurvature.add (hf : HasCurvature F a) (hg : HasCurvature G b) :
    HasCurvature (fun t => F t + G t) (a + b) := by
  obtain ⟨d, hd, ha⟩ := hf
  obtain ⟨e, he, hb⟩ := hg
  exact ⟨_, fun t => (hd t).fun_add (he t), ha.fun_add hb⟩

theorem HasCurvature.sub (hf : HasCurvature F a) (hg : HasCurvature G b) :
    HasCurvature (fun t => F t - G t) (a - b) := by
  obtain ⟨d, hd, ha⟩ := hf
  obtain ⟨e, he, hb⟩ := hg
  exact ⟨_, fun t => (hd t).fun_sub (he t), ha.fun_sub hb⟩

theorem HasCurvature.const_sub (hf : HasCurvature F a) (z : ℝ) :
    HasCurvature (fun t => z - F t) (-a) := by
  obtain ⟨d, hd, ha⟩ := hf
  exact ⟨_, fun t => (hd t).const_sub z, ha.fun_neg⟩

theorem HasCurvature.sub_const (hf : HasCurvature F a) (z : ℝ) :
    HasCurvature (fun t => F t - z) a := by
  obtain ⟨d, hd, ha⟩ := hf
  exact ⟨d, fun t => (hd t).sub_const z, ha⟩

theorem HasCurvature.sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {b : ι → ℝ}
    (h : ∀ i, HasCurvature (F i) (b i)) : HasCurvature (fun t => ∑ i, F i t) (∑ i, b i) := by
  unfold HasCurvature at h
  choose d hd hb using h
  exact ⟨fun t => ∑ i, d i t, fun t => HasDerivAt.fun_sum fun i _ => hd i t,
    HasDerivAt.fun_sum fun i _ => hb i⟩

theorem HasCurvature.quadratic (x a : ℝ) :
    HasCurvature (fun t => x + a * t ^ 2) (2 * a) := by
  refine ⟨fun t => 2 * a * t, fun t => ?_, ?_⟩
  · have h := ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul a).const_add x)
    simp only [sq]
    exact h.congr_deriv (by ring)
  · exact ((hasDerivAt_id' (0:ℝ)).const_mul (2 * a)).congr_deriv (by ring)

/-- The curvature at a minimum is nonnegative, without assuming continuity
of any second derivative. -/
theorem HasCurvature.nonneg (hf : HasCurvature F a) (h : ∀ t, F 0 ≤ F t) : 0 ≤ a := by
  obtain ⟨d, hd, ha⟩ := hf
  have hmin : IsLocalMin F 0 := .of_forall h
  have h0 := hmin.hasDerivAt_eq_zero (hd 0)
  by_contra! hn
  have hneg : ∀ᶠ t in 𝓝[>] (0:ℝ), d t < 0 := by
    filter_upwards [ha.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
      self_mem_nhdsWithin] with t ht ht0
    change 0 < t at ht0
    simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
    exact neg_of_mul_neg_right ht (inv_nonneg.mpr ht0.le)
  obtain ⟨t, ht, ht'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope F d (show 0 < t from ht)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have h1 : d z < 0 := ht' hz
  rw [he] at h1
  exact h1.not_ge (div_nonneg (sub_nonneg.mpr (h t)) (sub_nonneg.mpr (le_of_lt ht)))

theorem HasCurvature.mono (hf : HasCurvature F a) (hg : HasCurvature G b)
    (he : F 0 = G 0) (h : ∀ t, F t ≤ G t) : a ≤ b := by
  refine sub_nonneg.mp ((hg.sub hf).nonneg fun t => ?_)
  rw [he, sub_self]
  exact sub_nonneg.mpr (h t)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
