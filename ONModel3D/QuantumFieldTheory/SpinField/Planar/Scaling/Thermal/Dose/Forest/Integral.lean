module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Weight

/-! Summing the marked forests over all assignments of the lattice
bonds and magnetic sites. Each label uses volume R⁻³. The two extra
magnetic labels are included in the forest but not in the factorial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Exclusion (majorant)

variable {I : Type} [Fintype I] [DecidableEq I] {M R K n : ℕ} {a C : ℝ}
  {U : (I → LatticeBond) → ℝ}

/-- Pointwise forest majorization of the compensated kernel, as in (5).
The exponential prefactor includes the finitely many possible markings
of each tree. K and the exponent are independent of the total order. -/
def Dominated (M R K : ℕ) (a C : ℝ) (U : (I → LatticeBond) → ℝ) : Prop :=
  ∀ x ∈ positions I M R, ∃ r : I → ℝ, Radius R K x r ∧
    |U x| ≤ C ^ Fintype.card I * ∑ s ∈ roots I K, ∑ p ∈ parents s, weight R a s p x r

def mass (M R : ℕ) (U : (I → LatticeBond) → ℝ) : ℝ :=
  (∑ x ∈ positions I M R, U x) / ((R : ℝ)^3) ^ Fintype.card I

theorem Dominated.mass_bound (h : Dominated M R K a C U)
    (hR : 0 < R) (hK : 0 < K) (hC : 0 < C) (ha : 0 < a) (he : exponent a K < 3) :
    let N := Fintype.card I
    mass M R (fun x => |U x|) ≤
      (C * (2 * cost M (exponent a K)))^N *
      (size N ^ N * size N ^ (-(gain a K * N))) := by
  intro N
  choose! r hr hu using h
  let E := cost M (exponent a K)
  have hE : 0 < E := cost_pos M (exponent_pos ha K) he
  have hD : 0 ≤ E * (R : ℝ)^3 := by positivity
  have hsum := sum_bound ((exponent_le ha.le K).trans_lt he) hK hD
    (F := fun s p => ∑ x ∈ positions I M R, weight R a s p x (r x))
    (fun s _ p hp => integrate_weight M hR ha hK he s p hp r hr)
  rw [mass,div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := positions I M R)]
  refine (mul_le_mul_of_nonneg_left hsum (pow_nonneg hC.le _)).trans_eq ?_
  change C ^ N * ((2 * (E * (R : ℝ)^3)) ^ N *
    (size N ^ N * size N ^ (-(gain a K * N)))) = _
  rw [mul_pow C, mul_pow 2, mul_pow 2, mul_pow E]
  dsimp only [E,N]
  ring

theorem Dominated.coefficient (h : Dominated M R K a C U)
    (hR : 0 < R) (hK : 0 < K) (hC : 0 < C) (ha : 0 < a) (he : exponent a K < 3)
    (hn : Fintype.card I = n+2) :
    ‖mass M R U / (n.factorial : ℝ)‖ ≤
      majorant (constant (C * (2 * cost M (exponent a K)))) (gain a K) n := by
  have hE := cost_pos M (exponent_pos ha K) he
  have hz : |mass M R U| ≤ mass M R (fun x => |U x|) := by
    rw [mass,mass,abs_div,abs_of_nonneg (by positivity : 0 ≤ ((R:ℝ)^3) ^ Fintype.card I)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show (0:ℝ) ≤ n.factorial by positivity)]
  refine (div_le_div_of_nonneg_right hz (by positivity : (0:ℝ) ≤ n.factorial)).trans ?_
  have hx := h.mass_bound hR hK hC ha he
  dsimp only at hx
  let B := C * (2 * cost M (exponent a K))
  have hB : 0 ≤ B := by unfold B; positivity
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans ?_
  rw [hn]
  exact factorial_bound hB ((exponent_le ha.le K).trans_lt he) hK n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
