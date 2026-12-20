module

public import ONModel3D.StatisticalMechanics.LayerBridge.Free
public import ONModel3D.StatisticalMechanics.LayerBridge.Entropy
public import ONModel3D.StatisticalMechanics.Lateral.Speed
public import ONModel3D.StatisticalMechanics.Lateral.Join
import Mathlib.Tactic.Linarith

/-! At fixed cross section the trial increment is within a rim term
of the transfer growth rate. Compare the true marginal with the stationary
trial chain and with the free column before sending the column length to
infinity, as in ising-ii/lateral.md, lines 66–74. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β)

open Lateral

theorem pressure_le_increment (n : ℕ) (J : Finset Site)
    (hJ : neighborhood (column D.k D.B D.bottom n) ⊆ column D.k D.B D.bottom n ∪ J) :
    (spin N D.B hβ).pressure n - 12 * |D.β| * J.card ≤
      2 * meanLog D (spin N D.B hβ).b - meanLog D D.marginal + n * increment D hβ := by
  have he := mean_log_free_lower D hβ n J hJ
  refine (he.trans (sub_le_sub_left (marginal_log_le D n) _)).trans_eq ?_
  have hf := (continuous_freeWeight (N := N) D.β (column D.k D.B D.bottom n)).log
    fun σ => (freeWeight_pos _ _ σ).ne'
  have hg := (D.density n).continuous.log fun σ => (D.density_pos n σ).ne'
  rw [← integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_log_ratio D hβ n]

def rim (k : Fin 3) (L : ℕ) : ℝ := ((face k (L+1) \ face k L).card : ℝ)

theorem increment_cost {L : ℕ} (hL : D.B = face D.k L) (n : ℕ) :
    (spin N D.B hβ).pressure n - 12 * |D.β| * (2 * D.B.card + (n+1:ℝ) * rim D.k L) ≤
      2 * meanLog D (spin N D.B hβ).b - meanLog D D.marginal + n * increment D hβ := by
  let J := level D.k (face D.k L) (D.bottom-1) ∪
    level D.k (face D.k L) (D.bottom+n+1) ∪ wall D.k L D.bottom n
  have hj : neighborhood (column D.k D.B D.bottom n) ⊆ column D.k D.B D.bottom n ∪ J := by
    rw [hL]
    exact neighborhood_column _ _ _ _
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    (pressure_le_increment D hβ n J hj)
  rw [hL,rim]
  exact_mod_cast card_exterior_column_le D.k L D.bottom n

theorem speed_le_increment {L : ℕ} (hL : D.B = face D.k L) :
    speed (spin N D.B hβ) ≤ increment D hβ + 12 * |D.β| * rim D.k L := by
  let A := spin N D.B hβ
  let c := increment D hβ + 12 * |D.β| * rim D.k L
  let C := 2 * meanLog D A.b - meanLog D D.marginal - A.pressure 0 +
    2 * D.β * D.B.card + 12 * |D.β| * (2 * D.B.card + rim D.k L)
  refine le_of_tendsto (tendsto_slope A) (Eventually.of_forall fun i => ?_)
  by_contra! hv
  have hp : 0 < Prism.slope A.pressure i - c := sub_pos.mpr hv
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (Prism.slope A.pressure i - c))
  have he : C < n * (Prism.slope A.pressure i - c) := (div_lt_iff₀ hp).mp hn
  unfold C c A at he
  linarith only [he,increment_cost D hβ hL n,spin_pressure_lower N D.B hβ n i]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
