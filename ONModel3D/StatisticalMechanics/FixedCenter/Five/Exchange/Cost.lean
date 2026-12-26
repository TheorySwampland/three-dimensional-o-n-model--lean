module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Family
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Network

/-! Uniform costs for replacing the two conditional angular tables on a small set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange

open Filter MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange mean_add mean_sub mean_const_mul mean_neg mean_const mean_mono continuous_exchange)
open Large.Plane
open Moderate.Exchange
open Closure (q p slack power)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {H ρ F G : (V → Spin N) → ℝ} {u v : E → V} {J s : E → ℝ}
  {c D ε Λ : ℝ}

variable {P : Family N (Fin 5)}

variable [DecidableEq V] {l : ℕ} {t : ℝ}

def floorRadius (N : ℕ+) := 1 / (2 * (N:ℝ))

theorem radius_pos (N : ℕ+) : 0 < floorRadius N := by
  have h : 0 < (N:ℝ) := by exact_mod_cast N.pos
  unfold floorRadius
  positivity

theorem radius_le (N : ℕ+) : floorRadius N ≤ 1 := by
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast N.pos
  exact (div_le_one (by positivity)).mpr (by linarith)

structure Cost (N : ℕ+) (D : ℝ) where
  one : ℝ
  two : ℝ
  one_nonneg : 0 ≤ one
  two_nonneg : 0 ≤ two
  small : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {u v : E → V} {J : E → ℝ}, Network u v J D → Stable u v J q (floorRadius N) one
  large : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {u v : E → V} {J : E → ℝ}, Network u v J D → Stable u v J p (floorRadius N) two

theorem costs (N : ℕ+) (D : ℝ) : Nonempty (Cost N D) := by
  obtain ⟨B,hB,hs⟩ := stable D Closure.q_gt (radius_pos N) (radius_le N)
  obtain ⟨C,hC,ht⟩ := stable D Closure.p_gt (radius_pos N) (radius_le N)
  exact ⟨⟨B,C,hB,hC,hs,ht⟩⟩

def Cost.loss (A : Cost N D) (t : ℝ) : ℝ :=
  A.two + 5 * A.one + 2 * D - Real.log (room N) - Real.log t

theorem Cost.loss_nonneg (A : Cost N D) (hd : 0 ≤ D) (ht : 0 < t) (ht' : t ≤ 1) :
    0 ≤ A.loss t := by
  unfold loss
  linarith only [hd,A.one_nonneg,A.two_nonneg,Real.log_nonpos ht.le ht',
    Real.log_nonpos (room_pos N).le (room_le_one N)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange
end
