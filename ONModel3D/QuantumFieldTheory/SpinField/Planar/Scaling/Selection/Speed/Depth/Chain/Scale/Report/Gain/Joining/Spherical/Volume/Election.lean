module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Candidate

/-! The first successful candidate gives a measurable common chart with the required clearance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Network Network.Flow
open Atlas (Space)
open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Graph

variable {g : Graph} {B D : ℝ}

variable {A : ℝ}


open scoped Classical

theorem Protected.good (h : g.Protected D B) (hD : 2 ≤ D) (hB : 1 ≤ B)
    (hs : ∀ i, D * g.finalScale B i ≤ 1) :
    ∃ m, g.Clearance (D/2) B (candidate D B m g) := by
  rcases isEmpty_or_nonempty (Fin g.word.1) with he|he
  · exact ⟨0,fun i => (he.false i).elim⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (g.finalScale B)
    Finset.univ_nonempty
  have hd : 1 ≤ D := one_le_two.trans hD
  have hp := final_pos (g := g) hB i
  let p := displaced (g.point i) (D * g.finalScale B i)
  obtain ⟨h₁,h₂⟩ := displaced_bound (g.norm_point i)
    (mul_nonneg (zero_le_one.trans hd) hp.le) (hs i)
  change _ ≤ dist (g.point i) p at h₁
  change dist (g.point i) p ≤ _ at h₂
  refine ⟨i.val,fun j => ?_⟩
  rw [candidate,dite_eq_left i.isLt,neg_neg]
  change _ ≤ dist (g.point j) p
  by_cases e : i = j
  · subst j
    linarith only [h₁]
  have hj := final_pos (g := g) hB j
  have h₃ := dist_triangle (g.point i) (g.point j) p
  have h₄ := dist_triangle_right (g.point i) (g.point j) p
  rcases h e with h|h|h
  · unfold Separate at h
    linarith only [h,h₂,h₄,mul_pos (one_pos.trans_le hd) hj]
  · unfold Enclosed at h
    linarith only [h,hi j (Finset.mem_univ _),hole_le (g := g) hd hB j,
      le_mul_of_one_le_left hp.le hd,show 0 ≤ dist (g.point i) (g.point j) from dist_nonneg]
  · unfold Enclosed at h
    rw [dist_comm (g.point j) (g.point i)] at h
    linarith only [h,h₁,h₃,hole_le (g := g) hd hB i,
      mul_le_mul_of_nonneg_right hD hp.le,mul_pos (one_pos.trans_le hd) hj]



def eligible (D B : ℝ) (m : ℕ) (g : Graph) :=
  g.Clearance (D/2) B (candidate D B m g) ∨
    ∀ k, ¬ g.Clearance (D/2) B (candidate D B k g)

theorem exists_eligible (D B : ℝ) (g : Graph) : ∃ m, eligible D B m g := by
  by_cases h : ∃ m, g.Clearance (D/2) B (candidate D B m g)
  · obtain ⟨m,hm⟩ := h
    exact ⟨m,Or.inl hm⟩
  exact ⟨0,Or.inr (not_exists.mp h)⟩

def chosen (D B : ℝ) (g : Graph) : Space :=
  candidate D B (Nat.find (exists_eligible D B g)) g

theorem chosen_norm (D B : ℝ) (g : Graph) : ‖chosen D B g‖ = 1 := candidate_norm ..

theorem measurable_chosen (D B : ℝ) : Measurable (chosen D B) := by
  refine Measurable.find (measurable_candidate D B) (p := eligible D B) ?_
    (exists_eligible D B)
  intro m
  have hh := fun k => measurable_clearance (measurable_candidate D B k) (D/2) B
  unfold eligible
  rw [Set.ofPred_or,Set.ofPred_forall]
  exact (hh m).union (.iInter fun k => (hh k).compl)

theorem Protected.chosen_clear (h : g.Protected D B) (hD : 2 ≤ D) (hB : 1 ≤ B)
    (hs : ∀ i, D * g.finalScale B i ≤ 1) :
    g.Clearance (D/2) B (chosen D B g) := by
  obtain ⟨m,hm⟩ := h.good hD hB hs
  exact (Nat.find_spec (exists_eligible D B g)).resolve_right fun he => he m hm

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
