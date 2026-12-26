module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Prediction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Gram.Pair

/-! Random majorant for the two-column operator from the cross and residual estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Table.Partition
open Table.Moment (Bounded)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b B c : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {T : Finset (Fin f)} {l : Fin f → Fin M.B}

abbrev Twin (f : ℕ) := Fin f ⊕ Fin f

def label : Twin f → Fin f := Sum.elim id id

theorem twin_count (hf : f ≤ 2*r) (S : Finset (Twin f)) : #S ≤ 4*r := by
  refine (card_le_univ S).trans ?_
  simp only [Twin, Fintype.card_sum, Fintype.card_fin]
  omega

namespace Band

variable (D : Band M k b T l)

/-- The product cost attached to slots of either column, including a factor
for the number of partitions. -/
def toll (B c : ℝ) (u : Twin f) := 4 * r * D.price B c (label u)

def crossingCost (B c : ℝ) : Series (Twin f) ℝ :=
  expo (cross Sum.isLeft (level (fun _ => True) (fun S => ∏ u ∈ S, D.toll B c u / (4*r))))

theorem toll_nonneg (B c : ℝ) (u) : 0 ≤ D.toll B c u :=
  mul_nonneg (by positivity) (D.price_nonneg _ _ _)

theorem crossingCost_le (B c : ℝ) (hf : f ≤ 2*r) (S : Finset (Twin f)) :
    0 ≤ D.crossingCost B c S ∧ D.crossingCost B c S ≤ ∏ u ∈ S, D.toll B c u := by
  have hr := M.scales.r_pos
  exact Terminal.expo_price (g := Sum.isLeft) (fun _ => True) (D.toll_nonneg B c)
    (by positivity) (by exact_mod_cast twin_count hf S)

/-- A pointwise majorant for the conditional second moment operator. -/
def major (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (B c : ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  ∑ S : Finset (Twin f), D.crossingCost B c Sᶜ *
    D.lengthAt i j ν (fun a : ↥S => label a.val) σ

theorem major_bounded : Bounded (D.major i j ν B c) :=
  Bounded.sum _ fun S => (D.lengthAt_bounded (fun a : ↥S => label a.val)).const_mul _

theorem gram_bound (h : Control i j ν M k b c B) (hb : 1 ≤ b) (hc : 0 < c)
    (hr : 1+9*b ≤ r) (hf : f ≤ 2*r) (σ : SpinConfiguration N) :
    Bound (bend (fun u : Twin f => u.isLeft = true)
      (act (fun u => matrix M.box (D.masked (label u))) (pairMean (fun _ => True)
        (state ν.toMeasure) (scaled i j ν R M.box) (state (draw ν p σ)))))
      (D.major i j ν B c σ) := by
  have hl : LinearOn (state (draw ν p σ)) (scaled i j ν R M.box) :=
    expectation_state.linearOn fun x => signal_bound _ _ _ _ _
  let w : Series (Twin f) ℝ := fun S => ∏ u ∈ S, D.toll B c u / (4*r)
  refine (isCross_bound.gram_act (I := Fin f) (I' := Fin f) (fun _ => True)
    (state ν.toMeasure) (scaled i j ν R M.box) (E' := state (draw ν p σ))
    (fun x => hl _ x) _ (c := w) ?_).mono ?_
  · intro S hS _
    obtain ⟨_, hs, hs'⟩ := Terminal.crossing hS
    have hz : 4*(r:ℝ) ≠ 0 := by have := M.scales.r_pos; positivity
    have he : w S = ∏ u : ↥S, D.price B c (label u.val) := by
      change (∏ u ∈ S, D.toll B c u / (4*r)) = _
      rw [← prod_coe_sort S]
      exact prod_congr rfl fun u _ => mul_div_cancel_left₀ _ hz
    rw [he]
    exact D.joint_bound h hb hc hr (fun a : ↥S => label a.val)
      (by rw [Fintype.card_coe]; exact twin_count hf S) _ hs hs'
  · exact le_of_eq (sum_congr rfl fun S _ => mul_comm _ _)

theorem toll_product (B c : ℝ) :
    2 ^ Fintype.card (Twin f) * 1 * (∏ u, D.toll B c u) ≤
      (((r:ℝ)^(loss A B c + 2))^f * D.volume^c)^2 := by
  have hr : (8:ℝ) ≤ r := by exact_mod_cast (show 8 ≤ r by have := M.scales.order; omega)
  have hp := zero_lt_one.trans_le (cast_one M.scales.r_pos)
  have hv := D.volume_pos
  have he : ∏ u, D.toll B c u = ((4*(r:ℝ))^f * ∏ u, D.price B c u)^2 := by
    simp only [toll, prod_mul_distrib, prod_const, Fintype.prod_sum_type, card_univ,
      Twin, label, Sum.elim_inl, Sum.elim_inr, id_eq, Fintype.card_fin, Fintype.card_sum]
    rw [pow_add]
    ring
  rw [he, D.price_product, mul_one, Fintype.card_sum, Fintype.card_fin, pow_add, ← sq, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [Real.rpow_add hp, Real.rpow_two, mul_comm ((r:ℝ)^_)]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem major_rms (h : Control i j ν M k b c B) (hb : 1 ≤ b) (hc : 0 < c)
    (hr : 1+9*b ≤ r) (hf : f ≤ 2*r) :
    rms ν.toMeasure (D.major i j ν B c) ≤
      (((r:ℝ)^(loss A B c + 2))^f * D.volume^c)^2 := by
  let L (S : Finset (Twin f)) := D.lengthAt i j ν (fun a : ↥S => label a.val)
  have hl (S) : Bounded (L S) := D.lengthAt_bounded _
  refine (rms_sum univ (U := fun S σ => D.crossingCost B c Sᶜ * L S σ)
    (fun S => (hl S).const_mul _)).trans ?_
  have he (S : Finset (Twin f)) :
      rms ν.toMeasure (fun σ => D.crossingCost B c Sᶜ * L S σ) =
        rms ν.toMeasure (L S) * D.crossingCost B c Sᶜ :=
    (rms_scalar (D.crossingCost_le B c hf Sᶜ).1 _ _).trans (mul_comm _ _)
  simp_rw [he]
  refine le_trans (Terminal.sum_compl (H := 1) (w := D.toll B c)
    (fun S => ⟨rms_nonneg _ _, ?_⟩) (D.crossingCost_le B c hf)) (D.toll_product B c)
  have hr₁ := cast_one M.scales.r_pos
  rw [one_mul, ← prod_coe_sort S]
  refine (D.prediction h hb hc hr (fun a : ↥S => label a.val)
    (by rw [Fintype.card_coe]; exact twin_count hf S)).trans ?_
  exact prod_le_prod₀ (fun _ _ => D.price_nonneg _ _ _) fun _ _ =>
    le_mul_of_one_le_left (D.price_nonneg _ _ _) (by linarith : 1 ≤ 4*(r:ℝ))

end Band

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
