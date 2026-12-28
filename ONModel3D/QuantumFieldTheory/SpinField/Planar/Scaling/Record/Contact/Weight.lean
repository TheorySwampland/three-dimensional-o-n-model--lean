module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Plateau

/-! Two independent hits convert the pointwise charge amplitude in
the one-bridge estimate into the volume times the axial two-point
function of charge two. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Threshold Qualification Axis Filter
open IntegerCharge.Growth.History (State)

variable {ν : State} {i j N : ℕ}

/-- Endpoint and spatial margins used on the same finite lattice. -/
structure Annulus where
  C : ℕ
  a : ℝ
  A : ℝ
  L : ℕ
  room : 1 ≤ a * 2^L

/-- The magnetic normalization of the mean of the two bridges. -/
@[expose] noncomputable def cost (ν : State) (j : ℕ) (f : Leg N → Leg N → ℕ) :=
  mean betaChi_pos.le j f / axial ν (2^j)^2

@[expose] noncomputable def factor (V : Annulus) (K : ℝ) :=
  (3 * ((V.C : ℝ)+1))^3 * K^2

@[expose] def Hits (ν : State) (V : Annulus) (K : ℝ) (N i j : ℕ) : Prop :=
  ∀ z ∈ grid V.C i j,
    Thermal.Length.meanHit betaChi_pos.le V.a V.A N (2^i) j z * amplitude ν (2^i) ≤
      K * axial ν (2^j) * amplitude ν (2^j)

theorem Annulus.small (V : Annulus) (h : i + V.L ≤ j) :
    (2:ℝ)^i ≤ V.a * 2^j := by
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  calc
    _ ≤ (V.a * 2^V.L) * 2^i := le_mul_of_one_le_left (by positivity) V.room
    _ = V.a * 2^(i+V.L) := by rw [add_comm,pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h) ha.le

theorem weight_eq (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) :
    volumeWeight ν i = ((2:ℝ)^i)^3 * amplitude ν (2^i)^2 := by
  rw [volumeWeight,amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _)]

theorem cost_nonneg (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) (f : Leg N → Leg N → ℕ) :
    0 ≤ cost ν j f :=
  div_nonneg (mean_nonneg ..) (sq_pos_of_pos (axial_pos hν _)).le

theorem cost_le (ν : State) (j : ℕ) {f g : Leg N → Leg N → ℕ}
    (hg : Bounded g) (h : ∀ u v, f u v ≤ g u v) :
    cost ν j f ≤ cost ν j g :=
  div_le_div_of_nonneg_right (mean_le betaChi_pos.le j hg h) (sq_nonneg _)

private theorem hits_sum (hν : IsFreeBoundaryState betaChi ν)
    {V : Annulus} {K : ℝ} (h : Hits ν V K N i j) :
    (∑ z ∈ grid V.C i j, Thermal.Length.meanHit betaChi_pos.le V.a V.A N (2^i) j z ^ 2) *
      amplitude ν (2^i)^2 ≤
      ((grid V.C i j).card : ℝ) * (K * axial ν (2^j) * amplitude ν (2^j))^2 := by
  rw [Finset.sum_mul,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ _ (h z hz)
  exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ =>
    Thermal.Length.hit_nonneg betaChi_pos.le) (Nat.cast_nonneg _)) (amplitude_pos hν _).le

theorem cost_packing (hν : IsFreeBoundaryState betaChi ν)
    {V : Annulus} {K : ℝ} (hij : i + V.L ≤ j) (h : Hits ν V K N i j) :
    cost ν j (count (N := N) V.C V.a V.A j (2^i)) * volumeWeight ν i ≤
      factor V K * volumeWeight ν j := by
  have he : i ≤ j := by omega
  have hp : 0 < axial ν (2^j) := axial_pos hν _
  have hs := count_mean betaChi_pos.le N V.C V.A he (V.small hij) le_rfl
  have hu := (mul_le_mul_of_nonneg_right hs (sq_nonneg (amplitude ν (2^i)))).trans
    (hits_sum hν h)
  have hr := (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ((2 : ℝ)^i)^3)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (grid_card V.C he) (sq_nonneg _))
      (by positivity))
  rw [cost,weight_eq hν,weight_eq hν,div_mul_eq_mul_div,div_le_iff₀ (by positivity),factor]
  rw [div_pow] at hr
  convert hr using 1
  · ring
  · field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
