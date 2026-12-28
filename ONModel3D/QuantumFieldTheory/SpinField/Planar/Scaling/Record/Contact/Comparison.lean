module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Weight

/-! One-sided comparison at every dyadic scale from an interior
meeting and the one-bridge estimate. The near-diagonal scales use
a single enlargement of the outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Threshold Axis
open IntegerCharge.Growth.History (State)

/-- A lower bound on the joint mass of at least one interior meeting. -/
@[expose] def Cross (ν : State) (V : Annulus) (d : ℝ) : Prop :=
  ∀ j ≥ V.L, ∃ᶠ N in atTop, d ≤ cost ν j (meeting (N := N) V.C V.a V.A j)

/-- The upper bounds concern one bridge only. -/
@[expose] def Single (ν : State) (V : Annulus) (K : ℝ) : Prop :=
  ∀ i j, i + V.L ≤ j → ∀ᶠ N in atTop, Hits ν V K N i j

variable {ν : State} {V : Annulus} {d K : ℝ}

theorem together (hc : Cross ν V d) (hs : Single ν V K) (j : ℕ) (hj : V.L ≤ j) :
    ∃ᶠ N in atTop, d ≤ cost ν j (meeting (N := N) V.C V.a V.A j) ∧
      ∀ i, i + V.L ≤ j → Hits ν V K N i j := by
  have he : ∀ᶠ N in atTop, ∀ i ∈ Finset.Iic j, i + V.L ≤ j → Hits ν V K N i j := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    by_cases hi : i + V.L ≤ j
    · exact (hs i j hi).mono fun N hN _ => hN
    exact Eventually.of_forall fun _ h => (hi h).elim
  exact ((hc j hj).and_eventually he).mono fun _ h =>
    ⟨h.1,fun i hi => h.2 i (Finset.mem_Iic.mpr (by omega)) hi⟩

theorem weight_shift (hν : IsFreeBoundaryState betaChi ν) (j L : ℕ) :
    volumeWeight ν (j+L) ≤ ((2:ℝ)^L)^3 * volumeWeight ν j := by
  have hu := Charge.axial_antitone hν (show (2 : ℕ)^j ≤ 2^(j+L) from
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((2:ℝ)^(j+L))^3)).trans_eq
    (by rw [pow_add,volumeWeight]; ring)

theorem comparison (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d)
    (hc : Cross ν V d) (hs : Single ν V K) :
    ∃ M : ℝ, 0 < M ∧ ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j := by
  have hp : 0 ≤ factor V K := by unfold factor; positivity
  let B := factor V K * ((2:ℝ)^V.L)^3 / d
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),fun i j hij => ?_⟩
  obtain ⟨N,hn,hm⟩ := (together hc hs (j+V.L) (Nat.le_add_left ..)).exists
  have hi := Nat.add_le_add_right hij V.L
  have hl := hn.trans (cost_le ν (j+V.L) (bounded_count N V.C V.a V.A (j+V.L) (2^i))
    (meeting_le V.C V.a V.A (j+V.L) (2^i)))
  have hu := (mul_le_mul_of_nonneg_right hl (weight_pos hν i).le).trans
    (cost_packing hν hi (hm i hi))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) B) (weight_pos hν j).le)
  unfold B
  rw [div_mul_eq_mul_div,le_div_iff₀' hd,mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left (weight_shift hν ..) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
