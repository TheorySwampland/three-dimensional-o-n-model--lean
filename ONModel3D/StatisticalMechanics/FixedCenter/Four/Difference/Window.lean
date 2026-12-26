module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Score
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Coefficient
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A common range of time, center and noise cutoffs for the angular
dissipation and the large-count estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open Four.Stream
open Leaf (Side)

structure Window (b K R : ℝ) : Prop where
  hb : 0 < b
  hK : 0 ≤ K
  hR : 0 ≤ R
  hc : 2*b*(512:ℝ)^4 ≤ 1
  hk : 2*b*(2*K)^4 ≤ 1
  hz : 65536*(b*(4*K+1)+(b*K+2*R)^2) ≤ 1

namespace Window

variable {b K R s : ℝ} (w : Window b K R)

include w

theorem hK8 : b*K ≤ 1/8 := by
  linarith only [w.hz, sq_nonneg (b*K+2*R), w.hb]

theorem hR8 : R ≤ 1/8 := by
  have hk := mul_nonneg w.hb.le w.hK
  have h : b*K + 2*R ≤ 1/4 := by
    by_contra! hf
    nlinarith only [hf, w.hz, hk, w.hb]
  linarith

theorem pos (hs : s ∈ Ito.slab b) : 0 < s := (half_pos w.hb).trans_le hs.1

theorem product (hs : s ∈ Ito.slab b) : s*K ≤ 1 :=
  (mul_le_mul_of_nonneg_right hs.2 w.hK).trans (w.hK8.trans (by norm_num))

theorem scaled (hs : s ∈ Ito.slab b) :
    4 * (4*K + (1 + (s*K+2*R)^2/(2*s))) ≤ b⁻¹/16384 := by
  have hb := w.hb
  have hK := w.hK
  have hR := w.hR
  have hs' := w.pos hs
  have ht : (s*K+2*R)^2/(2*s) ≤ (b*K+2*R)^2/b :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_right hs.2 hK) _) 2)
      hb (by linarith only [hs.1])
  have h : 4*K+1+(b*K+2*R)^2/b ≤ b⁻¹/65536 := by
    apply le_of_mul_le_mul_right _ hb
    rw [add_mul, div_mul_cancel₀ _ hb.ne', div_mul_eq_mul_div, inv_mul_cancel₀ hb.ne']
    linarith only [w.hz]
  linarith only [ht,h]

theorem lower {T M : ℝ} (hs : s ∈ Ito.slab b) (hT : 1/2 ≤ T)
    (hM : 0 ≤ M) (h : 2*b*M ≤ 1) : M ≤ T/s := by
  rw [le_div_iff₀ (w.pos hs)]
  linarith only [mul_le_mul_of_nonneg_left hs.2 hM, hT, h]

theorem strength {T : ℝ} (hs : s ∈ Ito.slab b) (hT : 1/2 ≤ T) :
    2*K ≤ (T/s)^(1/4:ℝ) := by
  have hK := w.hK
  have h : 0 < T := by linarith
  have hs' := w.pos hs
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
    show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast]
  exact w.lower hs hT (by positivity) w.hk

variable {N : ℕ+} {V E : Type} (G : Graph N V E) {ω : Snapshot N V E}

theorem box (hs : s ∈ Ito.slab b) (hq : Flow.Bounded K ω.1)
    (hx : ∀ j, |ω.2 j| ≤ R) (i : Side E) :
    G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2 :=
  hq.radius G w.hb w.hK8 hs (fun j => (hx j).trans w.hR8) true i

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem loss_ge (a : E → ℝ) (hs : s ∈ Ito.slab b) (hq : Flow.Bounded K ω.1)
    (hx : ∀ j, |ω.2 j| ≤ R) (i : Side E) :
    cost G a b s ω i / 8192 - 3 * Real.exp (-(1 / (2*√b))) ≤
      Flow.loss G a ω.1 s ω.2 i := by
  have ht := w.box G hs hq hx
  have hT := pos_of_box G ht
  refine (Leaf.dissipation_ge G.u G.v (amp_nonneg G ω.1) a (w.pos hs) hs.2 hT
    (ht i) (w.lower hs (ht i).1 (by positivity) w.hc) ?_).2.2
  refine le_trans (mul_le_mul (hq.amp G true i) (ht i).2 (hT i).le w.hK) ?_
  rw [mul_comm]
  exact w.strength hs (ht i).1

end Window

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
