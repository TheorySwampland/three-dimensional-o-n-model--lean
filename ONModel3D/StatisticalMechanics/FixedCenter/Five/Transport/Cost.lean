module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Definition
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-! Differential and exchange properties of the separable cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open Set

variable {c : ℝ → ℝ}

theorem Smooth.hasDerivAt (h : Smooth c) (x : ℝ) : HasDerivAt c (deriv c x) x :=
  (h.contDiff.differentiable (by decide) x).hasDerivAt

theorem Smooth.hasDerivAt_deriv (h : Smooth c) (x : ℝ) :
    HasDerivAt (deriv c) (deriv (deriv c) x) x :=
  (h.contDiff.differentiable_deriv_two x).hasDerivAt

theorem Smooth.continuous_deriv (h : Smooth c) : Continuous (deriv c) :=
  h.contDiff.differentiable_deriv_two.continuous

theorem Smooth.continuous_deriv_deriv (h : Smooth c) : Continuous (deriv (deriv c)) :=
  (ContDiff.deriv' (n := 1) h.contDiff).continuous_deriv_one

theorem Smooth.strictMono_deriv (h : Smooth c) : StrictMono (deriv c) :=
  strictMono_of_deriv_pos h.pos

theorem Smooth.strictConvexOn (h : Smooth c) : StrictConvexOn ℝ univ c :=
  h.strictMono_deriv.strictConvexOn_univ_of_deriv h.contDiff.continuous

theorem Smooth.strict_swap (hc : Smooth c) {x x' y y' : ℝ} (hx : x < x') (hy : y' < y) :
    c (x - y') + c (x' - y) < c (x - y) + c (x' - y') := by
  have h : StrictAnti (fun t => c (t - y) - c (t - y')) := by
    apply strictAnti_of_deriv_neg
    intro t
    have hd (z : ℝ) : HasDerivAt (fun a => c (a - z)) (deriv c (t - z)) t := by
      simpa using! (hc.hasDerivAt (t - z)).comp t ((hasDerivAt_id' t).sub_const z)
    erw [((hd y).sub (hd y')).deriv]
    exact sub_neg.mpr (hc.strictMono_deriv (sub_lt_sub_left hy t))
  have e := h hx
  dsimp only at e
  linarith

theorem Smooth.swap (hc : Smooth c) {x x' y y' : ℝ} (hxy : (x - x') * (y - y') ≤ 0) :
    c (x - y') + c (x' - y) ≤ c (x - y) + c (x' - y') := by
  rcases lt_trichotomy x x' with h|h|h
  · rcases lt_trichotomy y' y with h'|h'|h'
    · exact (hc.strict_swap h h').le
    · rw [h']
    · exact ((mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr h')).not_ge hxy).elim
  · rw [h, add_comm]
  · rcases lt_trichotomy y y' with h'|h'|h'
    · rw [add_comm, add_comm (c (x - y))]
      exact (hc.strict_swap h h').le
    · rw [h']
    · exact ((mul_pos (sub_pos.mpr h) (sub_pos.mpr h')).not_ge hxy).elim

variable {ι : Type*} [Fintype ι]

theorem continuous_cost (h : Continuous c) :
    Continuous (cost (ι := ι) c) := by
  unfold cost
  fun_prop

theorem Smooth.contDiff_cost (h : Smooth c) : ContDiff ℝ 2 (cost (ι := ι) c) := by
  unfold cost
  exact ContDiff.sum fun i _ => h.contDiff.comp
    (((contDiff_apply ℝ (fun _ : ι => ℝ) i).comp contDiff_fst).sub
      ((contDiff_apply ℝ (fun _ : ι => ℝ) i).comp contDiff_snd))

theorem Smooth.lipschitzOnWith_cost (h : Smooth c) {K : Set (ι → ℝ)} (hK : IsCompact K) :
    ∃ L, LipschitzOnWith L (cost c) (K ×ˢ K) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hK.prod hK)
    (h.contDiff_cost.of_le (show 1 ≤ 2 by decide)).locallyLipschitz.locallyLipschitzOn

omit [Fintype ι]

theorem continuous_point (s : ℝ) : Continuous (point (ι := ι) s) := by
  unfold point
  fun_prop

theorem Smooth.continuous_speed (h : Smooth c) : Continuous (speed (ι := ι) c) := by
  have := h.continuous_deriv
  unfold speed
  fun_prop

theorem Smooth.continuous_weight (h : Smooth c) : Continuous (weight (ι := ι) c) := by
  have := h.continuous_deriv_deriv
  unfold weight
  fun_prop

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
