module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Edge
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Comparison with aligned terminal signs

At fixed amplitudes, an increasing bond event has maximal probability
when all terminal signs agree. The argument uses the four-functions
inequality before dividing by the two partition functions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

variable {V E : Type} [Fintype E] {x y : E → V} {J : E → ℝ}
    {u : V → I} {b d : E → Bool}

def bond (x y : E → V) (J : E → ℝ) (u : V → I) (b : E → Bool) : ℝ :=
  ∏ e, coefficient (bondStrength x y J u e) (b e)

theorem bond_nonneg (hJ : 0 ≤ J) (b : E → Bool) : 0 ≤ bond x y J u b :=
  Finset.prod_nonneg fun e _ => coefficient_nonneg (bondStrength_nonneg x y hJ u e) _

theorem bond_lattice (b d : E → Bool) :
    bond x y J u b * bond x y J u d = bond x y J u (b ⊓ d) * bond x y J u (b ⊔ d) := by
  simp only [bond, ← Finset.prod_mul_distrib, Pi.inf_apply, Pi.sup_apply]
  refine Finset.prod_congr rfl fun e _ => ?_
  rcases le_total (b e) (d e) with h | h
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, mul_comm]

variable [DecidableEq V] {M T : Finset V} {τ : V → Bool}

theorem weight_cut (c : V → Bool) :
    weight x y J u (signPut M τ c) b =
      bond x y J u b * (if aligned x y M τ b c then 1 else 0) := by
  by_cases h : aligned x y M τ b c
  · rw [ite_eq_left h, mul_one]
    exact Finset.prod_congr rfl fun e _ => (edge_signed _ _ _ _ _ _).trans (ite_eq_left (h e))
  · rw [ite_eq_right h, mul_zero]
    unfold aligned at h
    obtain ⟨e, he⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ e)
      ((edge_signed _ _ _ _ _ _).trans (ite_eq_right he))

variable [Fintype V]

def mass (x y : E → V) (J : E → ℝ) (M : Finset V) (u : V → I) (τ : V → Bool) (b : E → Bool) :=
  ∑ c, weight x y J u (signPut M τ c) b

theorem mass_nonneg (hJ : 0 ≤ J) (b : E → Bool) : 0 ≤ mass x y J M u τ b :=
  Finset.sum_nonneg fun _ _ => weight_nonneg _ _ hJ _ _ _

theorem mass_eq :
    mass x y J M u τ b = bond x y J u b * count x y M τ b := by
  simp only [mass, weight_cut, count, Finset.mul_sum]

theorem sum_mass :
    (∑ b, mass x y J M u τ b) = pinZ x y J M u τ := by
  unfold mass
  rw [Finset.sum_comm]
  simp only [sum_weight, pinZ]

theorem mass_compare (hJ : 0 ≤ J) (b d : E → Bool) :
    mass x y J M u τ b * mass x y J M u (plus V) d ≤
      mass x y J M u τ (b ⊓ d) * mass x y J M u (plus V) (b ⊔ d) := by
  simp only [mass_eq]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (bond x y J u (b ⊓ d)), bond_lattice]
  exact mul_le_mul_of_nonneg_left (count_compare _ _ _ _ _ _)
    (mul_nonneg (bond_nonneg hJ _) (bond_nonneg hJ _))

theorem order (hJ : 0 ≤ J) (P : (E → Bool) → Prop) (hp : Monotone P) :
    (∑ b, if P b then mass x y J M u τ b else 0) * pinZ x y J M u (plus V) ≤
      pinZ x y J M u τ * ∑ b, if P b then mass x y J M u (plus V) b else 0 := by
  rw [← sum_mass, ← sum_mass]
  refine four_functions_theorem_univ _ _ _ _
    (fun b => ite_nonneg (mass_nonneg hJ _) le_rfl) (mass_nonneg hJ)
    (mass_nonneg hJ) (fun b => ite_nonneg (mass_nonneg hJ _) le_rfl) ?_
  intro b d
  by_cases h : P b
  · rw [ite_eq_left h, ite_eq_left (hp le_sup_left h)]
    exact mass_compare hJ b d
  · rw [ite_eq_right h, zero_mul]
    exact mul_nonneg (mass_nonneg hJ _) (ite_nonneg (mass_nonneg hJ _) le_rfl)

omit [Fintype E] [Fintype V] in
def blocked (x y : E → V) (M T : Finset V) (b : E → Bool) : Prop :=
  ¬∃ c, aligned x y M (fun v => decide (v ∈ T)) b c

omit [Fintype E] [Fintype V] in
theorem blocked_mono (x y : E → V) (M T : Finset V) :
    Monotone (blocked x y M T) :=
  fun _ _ h hn ⟨c, hc⟩ => hn ⟨c, hc.mono h⟩

theorem blocked_eq (x y : E → V) (J : E → ℝ) (u : V → I) (M T : Finset V) (b : E → Bool) :
    (if blocked x y M T b then mass x y J M u (plus V) b else 0) =
      mass x y J M u (plus V) b - mass x y J M u (fun v => decide (v ∈ T)) b := by
  by_cases h : blocked x y M T b
  · simp only [h, ↓reduceIte, mass_eq, count_zero h, mul_zero, sub_zero]
  · obtain ⟨c, hc⟩ := not_not.mp h
    simp only [ite_eq_right h, mass_eq, count_eq hc, sub_self]

theorem blocked_le (hJ : 0 ≤ J) (M T : Finset V) (u : V → I) (τ : V → Bool) :
    (∑ b, if blocked x y M T b then mass x y J M u τ b else 0) ≤
      Uncolored.Tail.loss x y J M T u * pinZ x y J M u τ := by
  have hp : 0 < pinZ x y J M u (plus V) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hu := order (x := x) (y := y) (u := u) (M := M) (τ := τ) hJ _ (blocked_mono x y M T)
  simp only [blocked_eq, Finset.sum_sub_distrib, sum_mass] at hu
  apply (mul_le_mul_iff_left₀ hp).mp
  refine hu.trans_eq ?_
  unfold Uncolored.Tail.loss
  rw [mul_right_comm, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne', mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end
