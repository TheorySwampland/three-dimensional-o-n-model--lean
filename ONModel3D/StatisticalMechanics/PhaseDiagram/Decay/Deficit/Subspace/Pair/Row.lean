module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Pair.Smooth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Count

/-! A projected covariance row on a complete layer, including the mirror itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset

variable {η C A b ε : ℝ} {R d r k : ℕ} {S V : Finset Site} {L : Site → Site → ℝ}
    {p : ℤ} {M : Mesh A R r p ε}

theorem Pairing.smooth (h : Pairing S R η C L) (hd : 1 ≤ d) (hd' : d ≤ R)
    (hV : V ⊆ S) (hv : #V ≤ d^3) :
    ∑ y ∈ S, (∑ x ∈ V, L x y)^2 ≤ 502 * (d:ℝ)^3 * (C * gain R η d)^2 := by
  have he (y) : (∑ x ∈ V, L x y)^2 ≤
      2 * ((∑ x ∈ V, shortRange L d x y)^2 + (∑ x ∈ V, longRange L d x y)^2) := by
    rw [sum_congr rfl (fun x _ => range_split L d x y), sum_add_distrib]
    nlinarith [sq_nonneg ((∑ x ∈ V, shortRange L d x y) - (∑ x ∈ V, longRange L d x y))]
  refine (sum_le_sum fun y _ => he y).trans ?_
  rw [← mul_sum, sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h.smooth_short hd hd' hV hv)
    (h.smooth_long hd hV hv)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold expense
  field_simp
  ring

theorem Pairing.weighted (h : Pairing S R η C L) (hd : 1 ≤ d) (hd' : d ≤ R)
    (hV : V ⊆ S) (hv : #V ≤ d^3) (w : Site → ℝ) (hw : ∀ x, |w x| ≤ b / (d:ℝ)^3) :
    ∑ y ∈ S, (∑ x ∈ V, w x * L x y)^2 ≤ 502 * b^2 * expense R η C d := by
  have he (y) : (∑ x ∈ V, w x * L x y)^2 ≤ (b/(d:ℝ)^3)^2 * (∑ x ∈ V, L x y)^2 := by
    rw [← mul_pow]
    refine sq_le_sq.mpr (le_trans ?_ (le_abs_self _))
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (h.nonneg x y)]
    exact mul_le_mul_of_nonneg_right (hw x) (h.nonneg x y)
  refine (sum_le_sum fun y _ => he y).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h.smooth hd hd' hV hv) (sq_nonneg _)).trans_eq ?_
  unfold expense
  field_simp

theorem Basis.row (P : Basis M k b) (h : Pairing M.whole R η C L)
    {i : M.Part} {x : Site} (hx : x ∈ M.sites i) :
    ∑ y ∈ M.whole, (∑ z ∈ M.whole, P.lowKernel x z * L z y)^2 ≤
      502 * b^2 * expense R η C (M.edge i) := by
  have hv := (M.complete_part i _ hx).trans (M.part_subset i)
  have he := M.edges i
  have hl := P.low (M.edge i) he.1
  refine le_trans ?_ (h.weighted he.1 (he.2.trans (M.height_le i)) hv
    (card_cell_le _ _ _) (P.E (M.edge i) x) (hl.bound x))
  refine le_of_eq (sum_congr rfl fun y _ => congrArg (· ^ 2) ?_)
  simp_rw [P.kernel_layer hx]
  exact (hl.toLocal.sum_cell hv (fun z => L z y)).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
