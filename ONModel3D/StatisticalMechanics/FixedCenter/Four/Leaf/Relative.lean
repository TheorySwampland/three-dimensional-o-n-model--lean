module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Cancel

/-! Express the angular divergence in a second positive density.
This is a pointwise identity and requires only the first derivatives
of that density, with no probability or boundary hypotheses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

variable {p : (Side E → ℝ) → ℝ}

def relative (u v : E → V) (α : Side E → ℝ) (s : ℝ) (p : (Side E → ℝ) → ℝ)
    (T : Side E → ℝ) (i : Side E) :=
  partialD (fun R => Real.log (p R / density u v α 0 s R)) T i

theorem relative_eq (u v : E → V) (ha : 0 ≤ α) (hs : 0 < s) (hT : Pos T)
    (hp : 0 < p T) (hi : HasPartial p (partialD p T i) T i) :
    relative u v α s p T i = partialD p T i / p T - spaceRate u v α 0 s T i := by
  have hm := density_pos u v α 0 s T
  have h := hi.div (partial_density u v ha 0 hs hT i) hm.ne'
  unfold HasPartial at h
  have he := h.log (by rw [Function.update_eq_self]; exact (div_pos hp hm).ne')
  rw [Function.update_eq_self] at he
  exact he.deriv.trans (by field_simp)

theorem relative_divergence (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s) (hT : Pos T)
    (hp : 0 < p T) (hi : HasPartial p (partialD p T i) T i) :
    let m := density u v α 0 s
    let y := fun R => z u v α t s R i
    partialD (fun R => p R * y R) T i / p T =
      partialD (fun R => m R * y R) T i / m T + relative u v α s p T i * y T := by
  dsimp only
  rw [(hi.mul (partial_z u v ha t hs hT i).self).eq, divergence_z u v ha t hs hT,
    relative_eq u v ha hs hT hp hi]
  field_simp
  ring

def dissipation (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  ((terminal u v α t s T i)^2 - (central u v α t s T i)^2) / (2 * (T i)^2)

theorem dissipation_eq (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :
    dissipation u v α t s T i =
      1/2 * ((w u v α t s T i)^2 - (z u v α t s T i)^2) := by
  unfold dissipation w z
  ring

/-- Pointwise form of the pressure balance before integrating the weighted
divergence. The drift difference q and the density p can be arbitrary. -/
theorem cancel_relative (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) (hp : 0 < p T)
    (hi : ∀ i, HasPartial p (partialD p T i) T i) (q : Side E → ℝ) :
    let a := gain u v α t s
    deriv (fun y => gain u v α t y T) s +
      1/2 * ∑ i, secondD a T i + ∑ i, (drift u v α 0 s T i + q i) * partialD a T i -
      (∑ i, partialD (fun R => p R * z u v α t s R i) T i) / p T =
        ∑ i, (-dissipation u v α t s T i +
          q i * (w u v α t s T i + z u v α t s T i) -
            relative u v α s p T i * z u v α t s T i) := by
  intro a
  rw [(time_gain u v ha t hs hT).deriv, ← sum_neg_distrib, sum_div, mul_sum, sum_div,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold a
  have he := cancel_one u v ha t hs hT i
  dsimp only at he
  rw [gradient u v ha t hs hT] at he
  rw [gradient u v ha t hs hT, relative_divergence u v ha t hs hT hp (hi i), dissipation_eq]
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
