module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Criterion
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! The dyadic weight W is the volume times the squared axial
amplitude of the second harmonic. A single fixed dilation giving a
strict gain at every late starting point controls all earlier
contributions to the actual charge mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian
open IntegerCharge.Growth.History (State)

@[expose] noncomputable def volumeWeight (ν : State) (j : ℕ) :=
  ((2 : ℝ)^j)^3 * Charge.axial ν (2^j)

variable {ν : State} {k : ℕ} {a : ℝ}

theorem weight_pos (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    0 < volumeWeight ν j :=
  mul_pos (by positivity) (Qualification.kernel_pos hν _)

theorem weight_upper (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    volumeWeight ν j ≤ 125 * Charge.mass ν (2^j) := by
  let r := (2:ℕ)^j
  have hc : ((2:ℝ)^j)^3 ≤ (box r).card := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    unfold r
    exact_mod_cast Nat.pow_le_pow_left (show 2^j ≤ 2*2^j+1 by omega) 3
  have hv : 0 < ((box r).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos r)
  refine (mul_le_mul hc (Charge.axial_upper hν r) (Charge.axial_nonneg hν r) hv.le).trans_eq ?_
  rw [mul_left_comm,mul_div_cancel₀ _ hv.ne']

theorem shell_step (hν : IsFreeBoundaryState betaChi ν) (i k : ℕ) :
    Charge.mass ν (2^(i+k)) ≤ Charge.mass ν (2^i) +
      27 * ((2:ℝ)^k)^3 * volumeWeight ν i := by
  have hr : (2 : ℕ)^i ≤ 2^(i+k) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have hs := Finset.sum_sdiff (f := Charge.kernel ν) (Critical.Cut.box_subset hr)
  rw [Charge.mass,Charge.mass,← hs,add_comm]
  refine add_le_add_right (le_trans (Finset.sum_le_card_nsmul _ _
    (Charge.axial ν (2^i)) (fun x hx =>
      Charge.kernel_le_axial_of_notMem hν (Finset.mem_sdiff.mp hx).2)) ?_) _
  have hc : ((box (2^(i+k))).card : ℝ) ≤ 27 * ((2:ℝ)^(i+k))^3 := by
    have hh := StatisticalMechanics.Stiffness.Compact.box_card_le 1
      (show 1 ≤ (2 : ℕ)^(i+k) from one_le_pow₀ one_le_two)
    norm_num at hh
    exact hh
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hc)
    (Charge.axial_nonneg hν _)).trans_eq ?_
  rw [pow_add,volumeWeight]
  ring

theorem axis_of_step (hν : IsFreeBoundaryState betaChi ν) (hk : 0 < k) (ha : 0 < a)
    (h : ∀ᶠ i : ℕ in atTop, (1+a) * volumeWeight ν i ≤ volumeWeight ν (i+k)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c * Charge.mass ν (2^j) ≤ volumeWeight ν j := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  let Q := 27 * ((2 : ℝ)^k)^3
  let f (i : ℕ) := Charge.mass ν (2^i) / volumeWeight ν i
  obtain ⟨D,hD⟩ := ((Set.finite_Iic (m+k)).image f).bddAbove
  let B := max D (Q/a)
  have hb : 0 < B := lt_of_lt_of_le (by unfold Q; positivity) (le_max_right ..)
  have ht : Q ≤ B*a := (div_le_iff₀ ha).mp (le_max_right ..)
  refine ⟨B⁻¹,by positivity,fun j => (inv_mul_le_iff₀ hb).mpr ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases le_or_gt j (m+k) with hj|hj
    · exact (div_le_iff₀ (weight_pos hν j)).mp
        ((hD (Set.mem_image_of_mem f hj)).trans (le_max_left ..))
    · let i := j-k
      have he : i+k = j := Nat.sub_add_cancel (by omega)
      have hg := hm i (by omega)
      have hs := shell_step hν i k
      rw [he] at hg hs
      change Charge.mass ν (2^j) ≤ Charge.mass ν (2^i) + Q * volumeWeight ν i at hs
      exact hs.trans ((add_le_add (ih i (by omega))
        (mul_le_mul_of_nonneg_right ht (weight_pos hν i).le)).trans
        ((le_of_eq (by ring : _ = B*((1+a) * volumeWeight ν i))).trans
          (mul_le_mul_of_nonneg_left hg hb.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
