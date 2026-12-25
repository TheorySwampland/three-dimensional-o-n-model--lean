module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Dual
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Target
import Mathlib.Tactic

/-! Closed coordinate boxes in the capacity argument for plateau/hit.md (1).
An open neighbourhood contains a box extended by a fixed positive amount on each face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (point corner)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {l u : Fin 3 → ℝ} {r : ℝ} {O : Set Space}

def rect (l u : Fin 3 → ℝ) : Set Space := {x | ∀ k, l k ≤ x k ∧ x k ≤ u k}

theorem compact_rect (l u : Fin 3 → ℝ) : IsCompact (rect l u) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [rect, ofPred_forall]
    have hk (k : Fin 3) : Continuous fun x : Space => x k :=
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous
    exact isClosed_iInter fun k => (isClosed_le continuous_const (hk k)).inter
      (isClosed_le (hk k) continuous_const)
  · refine isBounded_iff_forall_norm_le.mpr ⟨2 * ∑ k, (|l k| + |u k|), fun x hx =>
      Tensor.norm_le_of_apply (by positivity) fun k => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => |l k| + |u k|)
      (fun k _ => by positivity) (Finset.mem_univ k))
    rw [abs_le]
    constructor
    · linarith [(hx k).1, neg_abs_le (l k), abs_nonneg (u k)]
    · linarith [(hx k).2, le_abs_self (u k), abs_nonneg (l k)]

theorem mem_interior_rect {x : Space} (hx : ∀ a, l a < x a ∧ x a < u a) :
    x ∈ interior (rect l u) := by
  rw [mem_interior_iff_mem_nhds]
  refine show ∀ᶠ y in 𝓝 x, ∀ a, l a ≤ y a ∧ y a ≤ u a from eventually_all.mpr fun a => ?_
  have hc : Continuous (fun z : Space => z a) := (EuclideanSpace.proj a : Space →L[ℝ] ℝ).continuous
  exact ((hc.tendsto x).eventually (Ioo_mem_nhds (hx a).1 (hx a).2)).mono fun _ h =>
    ⟨h.1.le, h.2.le⟩

theorem extend_rect (h : ∀ a, l a ≤ u a) (hO : IsOpen O) (hB : rect l u ⊆ O) :
    ∃ r : ℝ, 0 < r ∧ rect (fun a => l a - r) (fun a => u a + r) ⊆ O := by
  obtain ⟨δ, hδ, ht⟩ := (compact_rect l u).exists_cthickening_subset_open hO hB
  refine ⟨δ / 2, half_pos hδ, fun x hx => ?_⟩
  let z : Space := WithLp.toLp 2 fun a => max (l a) (min (u a) (x a))
  have hz : z ∈ rect l u := fun a => ⟨le_max_left _ _, max_le (h a) (min_le_left _ _)⟩
  refine ht (Metric.closedBall_subset_cthickening hz δ ?_)
  rw [mem_closedBall_iff_norm]
  refine (Tensor.norm_le_of_apply (half_pos hδ).le fun a => ?_).trans_eq (by ring)
  rw [PiLp.sub_apply]
  change |x a - max (l a) (min (u a) (x a))| ≤ _
  rcases hx a with ⟨h₁,h₂⟩
  rw [abs_le, le_sub_comm, sub_le_comm]
  constructor
  · exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
  · exact le_max_of_le_right (le_min (by linarith) (by linarith))

theorem inside_extend (l u : Fin 3 → ℝ) (hr : 0 < r) :
    rect l u ⊆ interior (rect (fun a => l a - r) (fun a => u a + r)) :=
  fun _ hx => mem_interior_rect fun a =>
    ⟨(sub_lt_self _ hr).trans_le (hx a).1, ((hx a).2).trans_lt (lt_add_of_pos_right _ hr)⟩

/-- Energy of a potential with the normalization of the Newton kernel. -/
def cost (ψ : Space → ℝ) : ℝ := (4 * Real.pi)⁻¹ * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2

theorem cost_nonneg (ψ : Space → ℝ) : 0 ≤ cost ψ :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

/-- An admissible potential of the origin. -/
structure Trial (l u : Fin 3 → ℝ) (ψ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  compact : HasCompactSupport ψ
  region : ∃ O, IsOpen O ∧ rect l u ⊆ O ∧ (0 : Space) ∉ closure O ∧
    ∀ x ∈ O, ψ x = ‖x - 0‖⁻¹

theorem Trial.off {ψ : Space → ℝ} (h : Trial l u ψ) : (0 : Space) ∉ rect l u := by
  obtain ⟨_, -, hB, h0, -⟩ := h.region
  exact fun hx => h0 (subset_closure (hB hx))

/-- The estimate for one fixed box after translating the root back to zero. -/
def BoxBound (h : Threshold.BoundaryState β ν) (i j : Fin N) : Prop :=
  ∀ l u : Fin 3 → ℝ, (∀ a, l a < u a) → ∀ ψ, Trial l u ψ → ∀ η : ℝ, 0 < η →
    ∀ᶠ R : ℕ in atTop, ∀ (x : Site) (S : Finset Site), (∀ s ∈ S, point R (s - x) ∈ rect l u) →
      ∀ᶠ k in atTop, weight h i j x S k / double i j ν R ≤ Chain.coefficient i j ν R * cost ψ + η

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
