module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Geometric
import Mathlib.Tactic.Ring

/-! A reconstruction kernel with an undamped center segment yields
the whole-line estimate with every sufficiently small discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ ρ K R : ℝ}
    {A : ℤ → H × H × H →L[ℝ] G} {P : H →L[ℝ] X}

/-- A reconstruction kernel on the fixed axis. The second term in
the entry bound permits undamped propagation along center directions
between layer zero and layer i. -/
structure Kernel (A : ℤ → H × H × H →L[ℝ] G) (P : H →L[ℝ] X) (ρ K : ℝ) where
  center : ℤ → X →L[ℝ] H
  row : ℤ → ℤ → G →L[ℝ] H
  anchor : ∀ i, ‖center i‖ ≤ K
  entry : ∀ i j, ‖row i j‖ ≤ K *
    (exp (-ρ * (j-i).natAbs) + (if j.natAbs ≤ i.natAbs then 1 else 0))
  recover : ∀ n : ℕ, ∀ z : ℤ → H, (∀ i : ℤ, n < i.natAbs → z i = 0) →
    ∀ i, z i = center i (P (z 0)) +
      ∑ j ∈ Icc (-(n:ℤ)-1) (n+1), row i j (A j (neighbors z j))

def inverseCost (γ ρ K : ℝ) := K * (1 + (sumCost (ρ-γ) + sumCost γ))

theorem inverseCost_pos (hγ : 0 < γ) (hρ : γ < ρ) (hK : 0 < K) :
    0 < inverseCost γ ρ K :=
  mul_pos hK (add_pos zero_lt_one (add_pos (sumCost_pos (sub_pos.mpr hρ)) (sumCost_pos hγ)))

theorem Kernel.bound (L : Kernel A P ρ K) (hγ : 0 < γ) (hρ : γ < ρ)
    (hK : 0 ≤ K) (hR : 0 ≤ R) {u : ℤ → G}
    (hu : ∀ i, ‖u i‖ ≤ R * discount γ i) (S : Finset ℤ) (i : ℤ) :
    ‖∑ j ∈ S, L.row i j (u j)‖ ≤
      K * R * ((sumCost (ρ-γ)+sumCost γ) * discount γ i) := by
  have hd := add_le_add (decaying hγ.le hρ S i) (accumulated hγ S i)
  rw [← add_mul, ← sum_add_distrib] at hd
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd (mul_nonneg hK hR)))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  exact ((L.row i j).le_opNorm _).trans ((mul_le_mul (L.entry i j) (hu j)
    (norm_nonneg _) ((norm_nonneg _).trans (L.entry i j))).trans_eq (by ring))

theorem Kernel.inverse (L : Kernel A P ρ K) (hγ : 0 < γ) (hρ : γ < ρ) (hK : 0 ≤ K) :
    Inverse A P γ (inverseCost γ ρ K) := by
  intro n z hz B hb hp hs i
  have hu := ((L.center i).le_opNorm _).trans
    (mul_le_mul (L.anchor i) hp (norm_nonneg _) hK)
  have hv := hu.trans (le_mul_of_one_le_right (mul_nonneg hK hb) (discount_one hγ.le i))
  rw [L.recover n z hz i]
  exact (norm_add_le _ _).trans ((add_le_add hv
    (L.bound hγ hρ hK hb hs _ i)).trans_eq (by unfold inverseCost; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
