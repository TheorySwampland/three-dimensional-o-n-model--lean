module

public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Arc
import Mathlib.Tactic

/-! Finite-dimensional tails from uniform coordinate exponential bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration

open MeasureTheory Finset
open scoped InnerProductSpace

variable {N : ℕ+} {v t : ℝ} {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem one_sided {f : X → ℝ} (hf : Continuous f) (hv : 0 < v)
    (h : ∀ a : ℝ, (∫ x, Real.exp (a * f x) ∂μ) ≤ Real.exp (v * a ^ 2)) (ht : 0 ≤ t) :
    μ.real {x | t ≤ f x} ≤ Real.exp (-(t ^ 2 / (4 * v))) := by
  let a := t / (2 * v)
  have ha : 0 ≤ a := by unfold a; positivity
  have hi := (hf.const_mul a).rexp.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hle := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le) hi
    (Real.exp (a * t))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (a * t))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha))) (Real.exp_pos _).le).trans
      (hle.trans ((h a).trans_eq ?_))
  rw [← Real.exp_add]
  congr 1
  unfold a
  field_simp
  ring

theorem two_sided {f : X → ℝ} (hf : Continuous f) (hv : 0 < v)
    (h : ∀ a : ℝ, (∫ x, Real.exp (a * f x) ∂μ) ≤ Real.exp (v * a ^ 2)) (ht : 0 ≤ t) :
    μ.real {x | t ≤ |f x|} ≤ 2 * Real.exp (-(t ^ 2 / (4 * v))) := by
  have hn (a : ℝ) : (∫ x, Real.exp (a * -f x) ∂μ) ≤ Real.exp (v * a ^ 2) := by
    simpa only [mul_neg, neg_mul, neg_sq] using h (-a)
  rw [two_mul]
  refine (measureReal_mono (s₂ := {x | t ≤ f x} ∪ {x | t ≤ -f x})
    (fun x hx => le_abs.mp (show t ≤ |f x| from hx))).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add (one_sided hf hv h ht) (one_sided hf.neg hv hn ht)

theorem large_coordinate (x : SpinSpace N) (h : t ≤ ‖x‖) :
    ∃ i, t / N.val ≤ |x i| := by
  have hn : (0 : ℝ) < N.val := by exact_mod_cast N.pos
  have he : x = ∑ i, EuclideanSpace.single i (x i) := by
    ext j
    rw [coord_sum]
    simp [EuclideanSpace.single, PiLp.single_apply]
  by_contra! h'
  apply h.not_gt
  conv_lhs => rw [he]
  refine (norm_sum_le _ _).trans_lt ((sum_lt_sum_of_nonempty (univ_nonempty (α := Fin N))
    (g := fun _ => t / N.val) fun i _ => ?_).trans_eq ?_)
  · simpa only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs] using h' i
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem vector_tail {f : X → SpinSpace N} (hf : Continuous f) (hv : 0 < v)
    (h : ∀ (i : Fin N) (a : ℝ), (∫ x, Real.exp (a * f x i) ∂μ) ≤ Real.exp (v * a ^ 2))
    (ht : 0 ≤ t) :
    μ.real {x | t ≤ ‖f x‖} ≤
      2 * N.val * Real.exp (-(1 / (4 * v * N.val ^ 2)) * t ^ 2) := by
  have hn : (0 : ℝ) < N.val := by exact_mod_cast N.pos
  let E (i : Fin N) := {x | t / N.val ≤ |f x i|}
  have hsub : {x | t ≤ ‖f x‖} ⊆ ⋃ i ∈ univ, E i := by
    intro x hx
    obtain ⟨i,hi⟩ := large_coordinate (f x) hx
    exact Set.mem_iUnion₂.mpr ⟨i, mem_univ _, hi⟩
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le univ E).trans ?_)
  have hc (i : Fin N) : Continuous fun x => f x i :=
    (EuclideanSpace.proj i : SpinSpace N →L[ℝ] ℝ).continuous.comp hf
  refine (sum_le_sum fun i _ => two_sided (hc i) hv (h i) (div_nonneg ht hn.le)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_comm _ (2 : ℝ)]
  congr 2
  ring


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration
end
