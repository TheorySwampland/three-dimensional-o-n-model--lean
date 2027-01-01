module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean
import Mathlib.Tactic.Positivity

/-! Compactly parametrized observable families. The spin
variable is only required to be measurable. Common bounds
justify taking expectations while the parameters move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity

open Critical Set MeasureTheory Real Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Insertion (cov cum mass_pos)

variable {A : Type*} [TopologicalSpace A]

structure Bounded (X : A → Observable) : Prop where
  measured : ∀ a, Measurable (X a)
  continuous : ∀ σ, Continuous (fun a => X a σ)
  uniform : ∃ C ≥ (0:ℝ), ∀ a σ, |X a σ| ≤ C

namespace Bounded

variable {X Y Z : A → Observable}

theorem constant {M : Observable} (h : IsBoundedObservable M) :
    Bounded (fun _ : A => M) := by
  obtain ⟨B,hB⟩ := h.2
  exact ⟨fun _ => h.1,fun _ => continuous_const,|B|,abs_nonneg _,
    fun _ σ => (hB σ).trans (le_abs_self B)⟩

theorem at_value (h : Bounded X) (a : A) : IsBoundedObservable (X a) := by
  obtain ⟨B,_,hb⟩ := h.uniform
  exact ⟨h.measured a,B,hb a⟩

theorem mul (h : Bounded X) (k : Bounded Y) : Bounded (fun a => X a * Y a) := by
  obtain ⟨B,hB,hb⟩ := h.uniform
  obtain ⟨C,hC,hc⟩ := k.uniform
  refine ⟨fun a => (h.measured a).mul (k.measured a),
    fun σ => (h.continuous σ).mul (k.continuous σ),B*C,mul_nonneg hB hC,fun a σ => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hb a σ) (hc a σ) (abs_nonneg _) hB

theorem neg (h : Bounded X) : Bounded (fun a => -X a) := by
  obtain ⟨B,hB,hb⟩ := h.uniform
  exact ⟨fun a => (h.measured a).neg,fun σ => (h.continuous σ).neg,B,hB,
    fun a σ => by rw [Pi.neg_apply,abs_neg]; exact hb a σ⟩

theorem sub (h : Bounded X) (k : Bounded Y) : Bounded (fun a => X a - Y a) := by
  obtain ⟨B,hB,hb⟩ := h.uniform
  obtain ⟨C,hC,hc⟩ := k.uniform
  exact ⟨fun a => (h.measured a).sub (k.measured a),fun σ =>
    (h.continuous σ).sub (k.continuous σ),B+C,add_nonneg hB hC,fun a σ =>
    (abs_sub (X a σ) (Y a σ)).trans (add_le_add (hb a σ) (hc a σ))⟩

theorem exp (h : Bounded X) : Bounded (fun a σ => Real.exp (X a σ)) := by
  obtain ⟨B,_,hb⟩ := h.uniform
  exact ⟨fun a => (h.measured a).exp,fun σ => (h.continuous σ).rexp,Real.exp B,
    (exp_pos _).le,fun a σ => by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (hb a σ))⟩

theorem smul [CompactSpace A] (h : Bounded X) {c : A → ℝ} (hc : Continuous c) :
    Bounded (fun a => c a • X a) := by
  obtain ⟨B,hB,hb⟩ := h.uniform
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨fun a => measurable_const.mul (h.measured a),fun σ => hc.mul (h.continuous σ),
    |C| *B,mul_nonneg (abs_nonneg _) hB,fun a σ => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul ((Real.norm_eq_abs _).symm.le.trans
    ((hC a (mem_univ a)).trans (le_abs_self C))) (hb a σ) (abs_nonneg _) (abs_nonneg _)

theorem expectation [FirstCountableTopology A] (h : Bounded X)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    Continuous (fun a => ∫ σ, X a σ ∂μ.toMeasure) := by
  obtain ⟨B,_,hb⟩ := h.uniform
  refine continuous_of_dominated (bound := fun _ => B)
    (fun a => (h.measured a).aestronglyMeasurable) ?_ (integrable_const _)
    (.of_forall h.continuous)
  exact fun a => .of_forall fun σ => (Real.norm_eq_abs _).le.trans (hb a σ)

end Bounded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity
end
