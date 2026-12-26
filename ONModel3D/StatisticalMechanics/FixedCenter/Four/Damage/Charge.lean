module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Ordinary
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Penalty
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Central

/-! Control the inner count by the terminal count and the ordinary
central strength. The resulting accounts for the two bonds use a
single bound per side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage

open Finset Four.Stream
open Leaf (Side)
open Five.Angular (Z F)
open Moderate.Exchange (tableGain)

variable {N : ℕ+} {V E : Type} {m : ℕ} {C R s : ℝ} {I : Finset E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph N V E) (t : E → ℝ)

def charge (s : ℝ) (q z : Snapshot N V E) (i : Side E) (d : ℝ) :=
  (Terminal.count G t i s q * d + |bonds G s z (i,true) - bonds G s q (i,true)|) +
  (Terminal.innerCount G t i s q * d + |bonds G s z (i,false) - bonds G s q (i,false)|)

theorem compare_gain (hs : 0 < s) (q z : Snapshot N V E) (d : Side E → ℝ)
    (h : ∀ a : Leaf.Bond E, bonds G s q a * Real.exp (-(d a.1)) ≤ bonds G s z a) :
    G.gain t s q - G.gain t s z ≤ ∑ i, charge G t s q z i (d i) := by
  have hle := compare_table (Leaf.src G.u G.v) (Leaf.dst V) (bonds_nonneg G hs q)
    (bonds_nonneg G hs z) (Leaf.bias t) (fun a => d a.1) h
  rw [Fintype.sum_prod_type] at hle
  simp only [Fintype.sum_bool] at hle
  exact hle

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem bonds_upper (s : ℝ) (q : Snapshot N V E) (i : Side E) :
    bonds G s q (i,true) ≤ center i q.1 * radius G s i q := by
  rw [bonds_k]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (vertex_le G i q.1)) (norm_nonneg _)

theorem charge_le (hs : 0 < s) (q z : Snapshot N V E) (i : Side E) (y : World N V E m)
    (hc : center i z.1 ≤ C) (hT : radius G s i z ≤ 2) :
    charge G t s q z i (gap G s i q y) ≤ scale C s * (old G t i s q + fresh G i y) := by
  have hc₀ : 0 ≤ C := (norm_nonneg _).trans hc
  have hk : bonds G s z (i,true) ≤ 2*C := by
    rw [mul_comm]
    exact (bonds_upper G s z i).trans (mul_le_mul hc hT (norm_nonneg _) hc₀)
  unfold charge
  rw [bonds_c, bonds_c]
  exact row_le hs hc₀ (Terminal.count_nonneg G t i hs q) (Terminal.central_le G t i hs q)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hT (bonds_nonneg G hs q _)
    (bonds_nonneg G hs z _) (bonds_upper G s q i) hk _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage
end
