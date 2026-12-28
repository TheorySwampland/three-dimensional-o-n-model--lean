module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Evolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Stability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Existence of an exact short trajectory and uniqueness at the last
weight. The allowed length is uniform over the initial data admitting
the same field and radius bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale

open Set MeasureTheory Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    [∀ r, CompleteSpace (T r)] {A : Operator E T} {z : ∀ r, T r} {C R : ℝ}
    {u v : ℝ → E} {a r s t : ℝ}

def feedback (A : Operator E T) (Z : ∀ r, ℝ → T r) (u : ℝ → E) (b : E) (t : ℝ) : E :=
  b + ∫ y in (0 : ℝ)..t, A.feedback (Z 1 y) (u y)

namespace Reserve

variable (J : Reserve A z C R) (hv : Travel v u) (hs : Small a C R) (hl : Travel.length u < a)
include J hv hs hl

theorem project_limit (hr : r ∈ Ioc (0 : ℝ) 1) (hp : s ∈ Ioo 0 r) (ht : t ∈ Icc (0 : ℝ) 1) :
    J.project r s (limit A z u a s t) = limit A z u a r t := by
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hp.1, hp.2.le.trans hr.2⟩
  have he := ((J.project r s).continuous.tendsto _).comp (J.tendsto hv hs hl hs' ht)
  exact tendsto_nhds_unique (he.congr fun n => (J.approx hv hs n).piece.project
    (target hv hs hl hs' ht n) hp.2 hr.2) (J.tendsto hv hs hl hr ht)

theorem response_limit (hr : r ∈ Ioc (0 : ℝ) 1) (hp : s ∈ Ioo 0 r)
    {p : ℝ} (hq : p ∈ Ioo 0 r) (ht : t ∈ Icc (0 : ℝ) 1) :
    A.response r s (limit A z u a s t) = A.response r p (limit A z u a p t) := by
  have hr' : r ∈ Ioc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.trans hr.1, hr.2⟩
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hp.1, hp.2.le.trans hr.2⟩
  have hq' : p ∈ Ioc (0 : ℝ) 1 := ⟨hq.1, hq.2.le.trans hr.2⟩
  rcases lt_trichotomy s p with he | rfl | he
  · rw [← J.project_limit hv hs hl hq' ⟨hp.1, he⟩ ht]
    exact (J.input _ hr' _ ⟨neg_one_lt_zero.trans hq.1, hq.2⟩ _
      ⟨neg_one_lt_zero.trans hp.1, he⟩ _ (J.close hv hs hl hs' ht)).symm
  · rfl
  rw [← J.project_limit hv hs hl hs' ⟨hq.1, he⟩ ht]
  exact J.input _ hr' _ ⟨neg_one_lt_zero.trans hp.1, hp.2⟩ _
    ⟨neg_one_lt_zero.trans hq.1, he⟩ _ (J.close hv hs hl hq' ht)

theorem feedback_continuous (hA : A.Bounds C) (b : E) :
    ContinuousOn (feedback A (limit A z u a) u b) (Icc 0 1) := by
  have hi := hv.integrable_apply ((J.solves hv hs hl b).feedback hA)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  exact continuousOn_const.add hc

end Reserve

theorem existence (hC : 0 < C) (hR : 0 < R) :
    ∃ a > (0 : ℝ), ∀ (A : Operator E T) (z : ∀ r, T r), A.Bounds C → Reserve A z C R →
      ∀ v u : ℝ → E, Travel v u → Travel.length u < a →
      ∀ b : E, ∃ (Z : ∀ r, ℝ → T r) (d : ℝ → E),
        A.Solves u Z d ∧ (∀ r ∈ Ioc (0 : ℝ) 1, Z r 0 = z r) ∧ d 0 = b ∧
        ContinuousOn d (Icc 0 1) ∧
        ∀ (Y : ∀ r, ℝ → T r) (e : ℝ → E), A.Solves u Y e →
          (∀ r ∈ Ioc (0 : ℝ) 1, Y r 0 = z r) → e 0 = b →
          EqOn (Z 1) (Y 1) (Icc 0 1) ∧ EqOn d e (Icc 0 1) := by
  obtain ⟨a, hs⟩ := Small.choose hC hR
  refine ⟨a, hs.positive, fun A z hA J v u hv hl b => ?_⟩
  have hb : feedback A (limit A z u a) u b 0 = b := by simp [feedback]
  have he := J.solves hv hs hl b
  refine ⟨limit A z u a, feedback A (limit A z u a) u b, he,
    fun _ hr => J.start hv hs hl hr, hb, J.feedback_continuous hv hs hl hA b, ?_⟩
  intro Y e hy hz hb'
  have hshort : 16 * C * Travel.length u < 1 := by
    linarith only [hs.ratio, mul_lt_mul_of_pos_left hl hC, mul_pos hC hs.positive]
  exact he.unique hy hA hv hC hshort (fun r hr => (J.start hv hs hl hr).trans (hz r hr).symm)
    (hb.trans hb'.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale
end
