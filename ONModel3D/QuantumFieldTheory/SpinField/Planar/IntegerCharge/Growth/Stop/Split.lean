module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Split.Cost

/-! Split the stopping estimate of large-charge/foldcharge.md at depth l.
The shallow part uses a product of two independent copies on each face.
The deep part retains the charge-two visit at the actual stopping site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Bridge.Prediction Scaling.Endpoint
open StatisticalMechanics.Directional (adjacent)

variable {ν : State} {R l : ℕ} {C D : ℝ}

namespace Split

private theorem edge_bound (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    {t u : Side → Site → ℝ} (ht : ∀ e, Admissible R e (t e))
    (hu : ∀ e, Admissible R e (u e)) {T : Site → ℝ} (htu : ∀ e, T ≤ t e ∧ T ≤ u e)
    (x y : Site) {s : ℝ}
    (hs : s ≤ ∑ e, if depth R e y ≤ l then 1 - t e y + (1 - u e y) else 0) :
    C * (inside R T x * s * twoPoint ν (sink R - y)) ≤
      ∑ e, (edge ν R l C e y * inside R (t e) x * (1 - u e y) +
        edge ν R l C e y * (1 - t e y) * inside R (u e) x) := by
  have hg := Threshold.twoPoint_nonneg hν (sink R - y)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (inside_nonneg R T x)) hg) hC.le).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  unfold edge
  split
  · have hm := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (inside_mono R (htu e).1 x) (sub_nonneg.mpr ((hu e).2.1 y)))
      (mul_le_mul_of_nonneg_left (inside_mono R (htu e).2 x) (sub_nonneg.mpr ((ht e).2.1 y))))
      (mul_nonneg hC.le hg)
    simp only [Pi.one_apply] at hm
    linarith only [hm]
  · simp

private theorem total (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hl : 8*l ≤ R)
    (h : ∀ t s η : Site → ℝ, 0 ≤ t → t ≤ 1 → (∀ x ∉ box R, t x = 0) →
      0 ≤ s → 0 ≤ η → s 0 = 0 → (∀ x ∉ box R, η x = 0) →
      (∀ x, 1 - t x ≤ s x + η x) →
      Threshold.axial ν (3*R) ≤ C * (∑ x ∈ box R, ∑ y ∈ adjacent x,
        inside R t x * s y * twoPoint ν (sink R - y)) +
        D * ∑ y ∈ box R, η y * visit ν R y)
    {t u : Side → Site → ℝ} (ht : ∀ e, Admissible R e (t e)) (hu : ∀ e, Admissible R e (u e)) :
    Threshold.axial ν (3*R) ≤ ∑ e, cost ν R l C D e (t e) (u e) := by
  obtain ⟨T,s,η,h₀,h₁,hout,hs,hη,hz,hη',hfail,htu,hsh,hde⟩ := product hl t u ht hu
  refine (h T s η h₀ h₁ hout hs hη hz hη' hfail).trans ?_
  unfold cost fee
  rw [Finset.sum_add_distrib, add_comm (C * _)]
  apply add_le_add
  · simp_rw [← Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset Side))]
    refine le_of_eq (Finset.sum_congr rfl fun y hy => ?_)
    rw [hde y hy, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold site
    split <;> ring
  · rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset Side))]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_le_sum fun y hy => edge_bound hν hC ht hu htu x y (hsh x hx y hy)

end Split

/-- Integrate out each pair of faces using the linear tests. The
two copies double both constants uniformly in the layer thickness. -/
theorem split_of_cut (hν : IsFreeBoundaryState betaChi ν)
    (hf : Scaling.Endpoint.FaceBound ν) (h : Cut ν) : Split ν := by
  obtain ⟨C,D,hC,hD,hcut⟩ := h
  refine ⟨2*C,2*D,by positivity,by positivity,fun R hR l _ hl => ?_⟩
  let q (e : Side) := 2*C * shallow ν R l e + 2*D * deep ν R l e
  change Threshold.axial ν (3*R) ≤ ∑ e, q e
  by_contra! hsmall
  let ε := (Threshold.axial ν (3*R) - ∑ e, q e) / 6
  have hε : 0 < ε := div_pos (sub_pos.mpr hsmall) (by norm_num)
  have hpair (e : Side) : ∃ t u, Admissible R e t ∧ Admissible R e u ∧
      Split.cost ν R l C D e t u < q e + ε := by
    by_contra! hbad
    exact (lt_add_of_pos_right (q e) hε).not_ge (Split.two_copy hν hf hC hD e hbad)
  choose t u ht hu he using hpair
  have hlt := (Split.total hν hC hl (hcut R hR) ht hu).trans_lt
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun e _ => he e))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    show Fintype.card Side = 6 by simp [Side]] at hlt
  norm_num only [Nat.cast_ofNat] at hlt
  dsimp only [ε] at hlt
  linarith only [hlt]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
