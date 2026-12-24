module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Jensen
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Point

/-! Use the coordinate mirror estimate in the six-point exchange
before expanding in terms of visits. The resulting convolution involves
a visit times a square root of the charge-two kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram Bridge
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β]

local notation "μ" => XY.freeState β
local notation "G" => spinTwoPoint μ

def radius (w : Site) : ℕ := Finset.univ.sup fun i => (w i).natAbs

variable (β) in
def envelope (w : Site) : ℝ := Real.sqrt (Charge.axial μ (radius w / 4))

omit [IsBoundaryPhase β] in
theorem envelope_nonneg (w : Site) : 0 ≤ envelope β w := Real.sqrt_nonneg _

theorem radius_le_sum (w : Site) : radius w ≤ ∑ i, (w i).natAbs :=
  Finset.sup_le fun i _ => Finset.single_le_sum (f := fun j => (w j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem radius_coord (w : Site) : ∃ i, radius w = (w i).natAbs := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (w i).natAbs)
  exact ⟨i,hi⟩

private theorem near_pair (hg : AxisLower β) {x y : Site}
    (hd : (∑ i, ((x-y) i).natAbs) ≤ (y 0).natAbs) :
    fourPoint μ y y x 0 ≤ 8 * envelope β (x-y) * G (x-y) := by
  have hy : G y ≤ G (x-y) :=
    (Threshold.twoPoint_le_axial Threshold.free_boundary y 0).trans (hg hd)
  rw [fourPoint_center,zero_sub]
  obtain ⟨i,hi⟩ := radius_coord (x-y)
  have hu : 4 * (radius (x-y) / 4) ≤ ((x-y) i).natAbs := by omega
  have hv : 4 * (radius (x-y) / 4) ≤ ((-y) 0).natAbs := by
    have := radius_le_sum (x-y)
    rw [Pi.neg_apply,Int.natAbs_neg]
    omega
  refine (point_bound_of_axis hg ⟨i,hu⟩ ⟨0,hv⟩).trans ?_
  rw [spinTwoPoint_neg (XY.freeState_stationary Threshold.beta_pos.le)]
  unfold envelope
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) (by positivity)).trans_eq ?_
  ring

private theorem wick_upper {x y : Site} (b : Site) (hy : G y ≤ G (x-y)) :
    fourPoint μ x 0 y b ≤ G (x-y) * (G b + G (b-x)) := by
  have hw := deficit_nonneg (Threshold.beta_pos (β := β)).le x 0 y b
  rw [Bridge.deficit,sub_zero,sub_zero,← neg_sub x y,
    spinTwoPoint_neg (XY.freeState_stationary Threshold.beta_pos.le)] at hw
  rw [mul_add,mul_comm (G (x-y)) (G (b-x))]
  exact (sub_nonneg.mp hw).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hy (Arm.spinTwoPoint_pos Threshold.beta_pos _).le))

omit [IsBoundaryPhase β] in
/-- The diagonal is allowed, since the mirror bound holds for h = 0.
Its exact contribution to the normalized six-point sum is one. -/
theorem six_self (b x : Site) : six β b x x = G b := by
  simp only [six,sixReading,div_self',one_mul,spinTwoPoint,XY.inner_eq]

theorem six_ratio_upper (hg : AxisLower β) (b : Site) {x y : Site}
    (hd : (∑ i, ((x-y) i).natAbs) ≤ (y 0).natAbs) :
    six β b x y / G b ≤
      Charge.kernel μ (x-y) * (1 + G (b-x) / G b) +
      8 * envelope β (x-y) * (Arm.visitMoment μ (x-y) (b-y) / G b) := by
  have hy : G y ≤ G (x-y) :=
    (Threshold.twoPoint_le_axial Threshold.free_boundary y 0).trans (hg hd)
  have hp := Arm.spinTwoPoint_pos (Threshold.beta_pos (β := β)) b
  have hx := Arm.spinTwoPoint_pos (Threshold.beta_pos (β := β)) (x-y)
  have he : six β b x y ≤ Charge.kernel μ (x-y) * (G b + G (b-x)) +
      8 * envelope β (x-y) * fourPoint μ x x y b := by
    apply le_of_mul_le_mul_right _ hx
    refine (six_upper b x y).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (wick_upper b hy)
      (Charge.kernel_nonneg Threshold.free_boundary _))
      (mul_le_mul_of_nonneg_left (near_pair hg hd)
        (fourPoint_nonneg Threshold.beta_pos.le _ _ _ _))).trans_eq ?_
    ring
  rw [fourPoint_shift_visit] at he
  refine (div_le_div_of_nonneg_right he hp.le).trans_eq ?_
  rw [add_div,mul_div_assoc,add_div,div_self hp.ne',mul_div_assoc]

/-- A common escaping sequence suffices for all the finitely many
displacements in a fixed window. The six-point readings themselves
need no individual limits. -/
theorem window_bound (hg : AxisLower β) {P : Site → ℝ} (hp : Arm.IsVisit β P)
    (S : Finset Site)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (∑ i, ((x-y) i).natAbs) ≤ (y 0).natAbs) :
    (∑ x ∈ S, P x)^2 ≤ 2 * ∑ x ∈ S, ∑ y ∈ S,
      (Charge.kernel μ (x-y) * (1+1) + 8 * envelope β (x-y) * P (x-y)) := by
  obtain ⟨b,hb,ht⟩ := Arm.boundary_shift_sequence β
  have h₁ (x : Site) : Tendsto (fun n => G (b n - x) / G (b n)) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg] using ht (-x)
  have h₂ (x y : Site) : Tendsto (fun n => Arm.visitMoment μ (x-y) (b n-y) / G (b n))
      atTop (𝓝 (P (x-y))) := by
    have hi : Function.Injective (fun w : Site => w-y) := fun _ _ h => sub_left_injective h
    have h := ((hp (x-y)).comp (hi.tendsto_cofinite.comp hb)).mul (h₁ y)
    rw [mul_one] at h
    simpa only [Function.comp_apply,div_mul_div_cancel₀
      (Arm.spinTwoPoint_pos Threshold.beta_pos _).ne'] using h
  refine le_of_tendsto_of_tendsto
    ((tendsto_finsetSum S (fun x _ => (hp x).comp hb)).pow 2)
    ((tendsto_finsetSum S (fun x _ => tendsto_finsetSum S fun y _ =>
      (((h₁ x).const_add 1).const_mul (Charge.kernel μ (x-y))).add
        ((h₂ x y).const_mul (8 * envelope β (x-y))))).const_mul 2) ?_
  filter_upwards with n
  refine (source_ratio_bound (b n) S).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    six_ratio_upper hg (b n) (hd x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
