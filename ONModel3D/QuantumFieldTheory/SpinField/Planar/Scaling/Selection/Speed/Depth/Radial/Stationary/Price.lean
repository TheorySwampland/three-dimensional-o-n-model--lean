module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Transfer.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Estimate

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Stationary

open Asymptotics Filter Real
open Meet (PositiveScale window depth)
open scoped Topology

variable {ι E T : Type*} [NormedAddCommGroup T] {l : Filter ι}
    {a b : ι → ℝ} {k : ℕ} {L C c : ℝ}

private theorem diminish (hL : 0 < L) (hc : 0 < c) {x y : ℝ} (h : y ≤ L*x) :
    c/L * y ≤ c*x := by
  apply (mul_le_mul_of_nonneg_left h (div_pos hc hL).le).trans_eq
  rw [← mul_assoc,div_mul_cancel₀ _ hL.ne']

private theorem adjust {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ L*y) (C : ℝ) :
    C*x ≤ |C| * L*y := by
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) hxy hx (abs_nonneg _)

variable (hL : 0 < L)
    (hwin : ∀ᶠ s in l, window a s ≤ L * window b s ∧ window b s ≤ L * window a s)
    (hdep : ∀ D : ℕ, 0 < D → ∀ᶠ s in l,
      (depth a D s:ℝ) ≤ L * depth b D s ∧ (depth b D s:ℝ) ≤ L * depth a D s)

include hL hwin in
theorem reserve {v : ℕ → ι → T} (h : Meet.Reserve l a v) : Meet.Reserve l b v := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c/L,div_pos hc hL,?_⟩
  filter_upwards [h] with B hB
  apply hB.trans
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hwin] with s hs
  rw [Real.norm_of_nonneg (exp_pos _).le,
    exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  apply diminish hL hc
  rw [mul_left_comm L]
  exact mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg B)

/- The total refinement error fits at the new integer depth.
All the intermediate levels are charged by the geometric series. -/
include hL hdep in
theorem adjacent {v : ℕ → ι → T} {z : ι → T}
    (h : Meet.Adjacent l a v z) : Meet.Adjacent l b v z := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c/L,div_pos hc hL,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with D hD hD'
  obtain ⟨K,hK,h⟩ := hD
  have hr : 0 < 1 - exp (-c) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hp := add_nonneg (div_nonneg hK hr.le) hK
  refine ⟨_,hp,?_⟩
  filter_upwards [h,hdep D hD'] with s hs he
  refine ⟨depth b D s,le_rfl,fun _ => v D s,rfl,?_,?_⟩
  · apply (hs.bound hc hK).trans
    apply mul_le_mul_of_nonneg_left _ hp
    rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact diminish hL hc he.2
  intro j hj
  exact False.elim ((Finset.mem_Ico.mp hj).2.not_ge (Finset.mem_Ico.mp hj).1)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ T]
    {raw : ι → FormalMultilinearSeries ℝ E T} {Z : ι → T}
    {cut : ℕ → ι → T →L[ℝ] T} {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T}
    (ha : PositiveScale l a)

include hL hwin hdep ha

theorem estimate (h : Meet.Estimate l a raw Z cut layer) :
    Meet.Estimate l b raw Z cut layer where
  bounded := h.bounded
  continuous := h.continuous
  stationary := reserve hL hwin h.stationary
  exterior i := reserve hL hwin (h.exterior i)
  adjacent B i := adjacent hL hdep (h.adjacent B i)
  growth B := by
    obtain ⟨C,hC⟩ := h.growth B
    refine ⟨|C| * L,?_⟩
    filter_upwards [hC,eventually_gt_atTop 0] with D hD hD' i ε hε
    apply (hD i (ε/L) (div_pos hε hL)).trans
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [hwin,hdep D hD',ha.large] with s hs he hx
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    exact add_le_add (adjust (zero_le_one.trans hx) hs.1 C) (diminish hL hε he.1)

theorem prediction {y : ι → E} (hk : (fun s => a s ^ k) =O[l] b)
    (h : Meet.Prediction l y a Z cut layer) :
    Meet.Prediction l y b Z cut layer := by
  intro B
  obtain ⟨C,c,hc,h⟩ := h B
  refine ⟨|C| * L,c/L,div_pos hc hL,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with D hD hD'
  obtain ⟨u,hu,hm⟩ := hD
  refine ⟨u,hu.trans ?_,fun A => ?_⟩
  · apply IsBigO.of_norm_eventuallyLE
    filter_upwards [hwin,hdep D hD',ha.large] with s hs he hx
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    exact sub_le_sub (adjust (zero_le_one.trans hx) hs.1 C) (diminish hL hc he.2)
  filter_upwards [hm (k*A)] with m hm'
  apply hm'.trans
  apply IsBigO.mul _ (Transfer.power hk A)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hwin,ha.large] with s hs hx
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  exact adjust (zero_le_one.trans hx) hs.1 C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Stationary
end
