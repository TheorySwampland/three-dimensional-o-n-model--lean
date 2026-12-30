module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded functions with a given list of moment bounds. The lists add
under sums, and translation keeps them. The sup norm is not part of the
list and may grow with the block width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {C D : ℕ → ℝ} {f g : X → ℝ}

structure Tame (μ : Measure X) (C : ℕ → ℝ) (f : X → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ B, ∀ x, |f x| ≤ B
  size : ∀ k : ℕ, 1 ≤ k → lpNorm f k μ ≤ C k

namespace Tame

theorem mono (h : Tame μ C f) (hC : ∀ k, 1 ≤ k → C k ≤ D k) : Tame μ D f :=
  ⟨h.measurable,h.bounded,fun k hk => (h.size k hk).trans (hC k hk)⟩

theorem zero (hC : ∀ k, 0 ≤ C k) : Tame μ C fun _ => 0 :=
  ⟨measurable_const,⟨0,fun _ => (abs_zero).le⟩,fun k _ => (lpNorm_fun_zero _ _).trans_le (hC k)⟩

variable [IsProbabilityMeasure μ]

theorem memLp (h : Tame μ C f) (k : ℝ≥0∞) : MemLp f k μ := by
  obtain ⟨B,hB⟩ := h.bounded
  exact MemLp.of_bound h.measurable.aestronglyMeasurable B (.of_forall hB)

omit [IsProbabilityMeasure μ] in
theorem of_moment (hm : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (h : ∀ k : ℕ, 1 ≤ k → (∫ x, |f x|^k ∂μ) ≤ C k) : Tame μ (fun k => max 1 (C k)) f := by
  refine ⟨hm,⟨B,hB⟩,fun k hk => ?_⟩
  have h₁ := (lpNorm_power hm.aestronglyMeasurable (show 0 < k by omega)).trans_le (h k hk)
  have h₂ : lpNorm f k μ ^ k ≤ (max 1 (C k))^k :=
    h₁.trans ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega)))
  exact (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (by omega)).mp h₂

omit [IsProbabilityMeasure μ] in
theorem moment (h : Tame μ C f) {k : ℕ} (hk : 1 ≤ k) : (∫ x, |f x|^k ∂μ) ≤ C k^k := by
  rw [← lpNorm_power h.measurable.aestronglyMeasurable (show 0 < k by omega)]
  exact pow_le_pow_left₀ lpNorm_nonneg (h.size k hk) k

theorem add (h : Tame μ C f) (h' : Tame μ D g) :
    Tame μ (fun k => C k + D k) fun x => f x + g x := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨B',hB'⟩ := h'.bounded
  refine ⟨h.measurable.add h'.measurable,⟨B+B',fun x =>
    (abs_add_le _ _).trans (add_le_add (hB x) (hB' x))⟩,fun k hk => ?_⟩
  exact (lpNorm_add_le (h.memLp k) (by exact_mod_cast hk)).trans
    (add_le_add (h.size k hk) (h'.size k hk))

omit [IsProbabilityMeasure μ] in
theorem mul (h : Tame μ C f) (a : ℝ) : Tame μ (fun k => |a| * C k) fun x => a * f x := by
  obtain ⟨B,hB⟩ := h.bounded
  refine ⟨h.measurable.const_mul a,⟨|a| * B,fun x =>
    (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg a))⟩,fun k hk => ?_⟩
  have h₁ := lpNorm_const_smul a f μ (p := k)
  rw [coe_nnNorm,Real.norm_eq_abs] at h₁
  exact h₁.trans_le (mul_le_mul_of_nonneg_left (h.size k hk) (abs_nonneg a))

theorem sub (h : Tame μ C f) (h' : Tame μ D g) :
    Tame μ (fun k => C k + D k) fun x => f x - g x := by
  have hh := h.add (h'.mul (-1))
  simpa only [neg_one_mul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] using hh

/-- Sums with weights of total size W. -/
theorem sum {I : Type*} (s : Finset I) {w : I → ℝ} {F : I → X → ℝ} {W : ℝ} (hC : ∀ k, 0 ≤ C k)
    (hW : ∑ i ∈ s, |w i| ≤ W) (h : ∀ i ∈ s, Tame μ C (F i)) :
    Tame μ (fun k => W * C k) fun x => ∑ i ∈ s, w i * F i x := by
  classical
  have hs : Tame μ (fun k => (∑ i ∈ s, |w i|) * C k) fun x => ∑ i ∈ s, w i * F i x := by
    clear hW
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,zero_mul] using zero (μ := μ) (C := fun _ => 0) (fun _ => le_rfl)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi,add_mul]
      exact ((h i (Finset.mem_insert_self i s)).mul (w i)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  exact hs.mono fun k _ => mul_le_mul_of_nonneg_right hW (hC k)

omit [IsProbabilityMeasure μ] in
theorem comp (h : Tame μ C f) {t : X → X} (ht : MeasurePreserving t μ μ) :
    Tame μ C fun x => f (t x) := by
  obtain ⟨B,hB⟩ := h.bounded
  refine ⟨h.measurable.comp ht.measurable,⟨B,fun x => hB _⟩,fun k hk => le_trans (le_of_eq ?_) (h.size k hk)⟩
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving h.measurable.aestronglyMeasurable ht)

end Tame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
