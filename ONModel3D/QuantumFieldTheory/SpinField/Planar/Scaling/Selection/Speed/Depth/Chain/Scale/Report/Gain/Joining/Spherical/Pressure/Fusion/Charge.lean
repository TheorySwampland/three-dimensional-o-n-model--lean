module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Coarse

/-! A marked scalar cluster pays for every occupied site of its
support. Only the centered pieces require a separate budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {I X : Type} {G : Gas I} {S : Finset I}
    {U : I → Finset X} {N : X → Finset X}
    {d rank : I → ℕ} {a : I → ℂ} {B : ℝ}

def degree (d : I → ℕ) : Atom I → ℕ
  | .inl i => d i
  | .inr t => ∑ i ∈ t, d i

def weight (G : Gas I) (rank : I → ℕ) (a : I → ℂ) (W : I → ℝ) : Atom I → ℝ
  | .inl i => W i
  | .inr t => ‖correction G rank a t‖

theorem charge (h : Local G S U N d B a) (hr : Set.InjOn rank ↑S)
    {W : I → ℝ} {C : ℝ}
    (hc : ∀ x, ∑ i ∈ S with x ∈ U i, W i * exp (2*(d i : ℝ)) ≤ C) (x : X) :
    ∑ i ∈ atoms G S with x ∈ region U i,
      weight G rank a W i * exp (2*(degree d i:ℝ)) ≤ C + 4*B := by
  rw [atoms,sum_filter,sum_disjSum]
  simp only [region,weight,degree]
  have hl := hc x
  rw [sum_filter] at hl
  refine add_le_add hl (le_trans ?_ (h.adjust hr x))
  rw [sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
  intro t _ _
  exact ite_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) le_rfl

theorem region_size (h : ∀ i ∈ S, (U i).card ≤ d i) :
    ∀ i ∈ atoms G S, (region U i).card ≤ degree d i := by
  rintro (i|t) hi
  · exact h i (inl_mem_disjSum.mp hi)
  have ht : t ⊆ S := mem_powerset.mp (mem_filter.mp (inr_mem_disjSum.mp hi)).1
  exact (card_biUnion_le).trans (sum_le_sum fun i hi => h i (ht hi))

theorem weight_nonneg {W : I → ℝ} (hw : ∀ i, 0 ≤ W i) (i : Atom I) :
    0 ≤ weight G rank a W i := by
  cases i
  · exact hw _
  exact norm_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
