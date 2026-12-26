module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange.Family
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange.Pair

/-! The common replacement test works for families of at most five planes.
Absorb the unused planes into the coefficient of the distinguished plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange

open LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane
open Moderate.Exchange
open Five (Network Stable)
open Five.Exchange (Cost expect upper expect_add expect_sum expect_const floorRadius radius_pos radius_le)
open Five.Closure (p q p_gt)

variable {N : ℕ+} {V E L : Type} [Fintype V] [Fintype E] [Fintype L]
  {u v : E → V} {J : E → ℝ} {D t : ℝ}

def tilt (u v : E → V) (J s : E → ℝ) (P : Family N L) (k : L) : (V → Spin N) → ℝ :=
  localRatio (P.first k) (P.second k) u v J 0 s

variable [DecidableEq V] (A : Cost N D) (h : Network u v J D)
include h

theorem inflated {z : ℝ} (hz : 0 ≤ z) :
    Stable u v J p (floorRadius N) (A.two + z) := by
  intro y w hy hw hr s
  exact (A.large h y w hy hw hr s).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz) (by positivity)))

theorem control [DecidableEq L] (hL : Fintype.card L ≤ 5) (ht : 0 < t) (ht₁ : t < 1)
    (P : Family N L) (k : L) (s : E → ℝ) (l : ℕ) :
    p * 4^l * Large.gain u v J (P.first k) (P.second k) (exchange u v J) s +
      ((∑ i ∈ univ.erase k, expect (exchange u v J) (tilt u v J s P k)
        (fun σ => A.replacement u v J s l t (radii P i σ))) + Fintype.card V * Real.log (1-t)) ≤
      Real.log (familyRatio P u v J (exchange u v J) (fun _ e => p * (2^l * s e))) := by
  let f (i : L) (σ : V → Spin N) := A.replacement u v J s l t (radii P i σ)
  have hH := continuous_exchange u v J N
  have hf (i) : Continuous (f i) :=
    (continuous_price h.strength q 0 (A.loss t) (floorRadius N) _).comp (continuous_radii P i)
  have hf' : Continuous fun σ => ∑ i ∈ univ.erase k, f i σ :=
    continuous_finsetSum _ fun i _ => hf i
  have hr : Continuous (tilt u v J s P k) := continuous_localRatio s
  have hp (σ) : 0 < tilt u v J s P k σ :=
    zero_lt_one.trans_le (one_le_localRatio h.strength (fun _ => le_rfl) s σ)
  rw [gain_eq (P.ne k) h.strength, ratio h.strength, ← expect_sum hH hr hf,
    ← expect_const hH hr hp ((Fintype.card V:ℝ)*_), ← expect_add hH hr hf' continuous_const]
  refine upper h ht ht₁ hp hr (hf'.add continuous_const) (continuous_rise h.strength P _ |>.rexp)
    (fun _ => Real.exp_pos _) (one_le_mul_of_one_le_of_one_le p_gt.le
      (one_le_pow₀ (by norm_num))) ?_
  intro σ
  have hz : 0 ≤ (5 - Fintype.card L) * A.one :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hL)) A.one_nonneg
  have hb := le_log_trial (D := D) h.strength A.one_nonneg (add_nonneg A.two_nonneg hz)
    (radius_pos N).le (radius_le N) (radius_pos N).le le_rfl le_rfl
    (A.small h) (inflated A h hz) P k l s (A := 0) ht ht₁
    (by unfold Cost.loss; ring) (A.loss_nonneg h.nonneg ht ht₁.le) σ
  simp only [zero_mul, add_zero] at hb
  rw [localRatio_eq (P.ne k), ← add_assoc]
  exact hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange
end
