module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Boundary
import Mathlib.Tactic

/-! The bound is uniform in the parameter. For fixed modulus tolerance ε
the mesh size Δ can be taken to zero, leaving a term proportional to ε². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Scalar ι} {V : Vector ι}
    {b C K ε : ℝ} {n : ℕ}

def bound (ι : Type) [Fintype ι] (b C K ε Δ : ℝ) :=
  2 * (2 * ((b / 2) ^ 2 * (leading ι (small (Fintype.card ι) * ε) +
      trailing ι (large (Fintype.card ι) C K) * Δ) +
    (b / 2) * leading ι (variation (Fintype.card ι) C) * Δ) +
      2 * (endpoint ι C b + endpoint ι C (b / 2)) * Δ ^ 2)

namespace Control

variable (h : Control b f V C) (hb : 0 < b) (hn : 0 < n) (h1 : size b n ≤ 1)
include h hb hn h1

theorem rest_sum (m : Modulus b f V ε K) :
    SecondMoment (law (2*n) ι (size b n)) (fun W => ∑ j ∈ later n, rest f V b n j W)
      ((b / 2) ^ 2 * (leading ι (small (Fintype.card ι) * ε) +
        trailing ι (large (Fintype.card ι) C K) * size b n)) := by
  have he := SecondMoment.sum (s := later n) (u := rest f V b n)
    (fun _ hj => h.rest_moment hb hn h1 m hj)
  rw [later_card] at he
  refine he.mono (le_of_eq ?_)
  rw [← time_first b hn, time]
  ring

theorem fluctuation_sum :
    SecondMoment (law (2*n) ι (size b n))
      (fun W => ∑ j ∈ later n, fluctuation f V b n j W)
      ((b / 2) * leading ι (variation (Fintype.card ι) C) * size b n) := by
  have he := SecondMoment.orthogonal (s := later n) (u := fluctuation f V b n)
    (fun _ hj => h.fluctuation_moment hb hn h1 hj)
    (fun _ hk _ hj => h.orthogonal hb hn h1 hk hj)
  rw [later_card] at he
  refine he.mono (le_of_eq ?_)
  rw [← time_first b hn, time]
  ring

theorem estimate (m : Modulus b f V ε K) :
    SecondMoment (law (2*n) ι (size b n)) (error f V b n) (bound ι b C K ε (size b n)) := by
  rw [funext (error_eq f V hb hn)]
  exact ((h.rest_sum hb hn h1 m).add (h.fluctuation_sum hb hn h1)).add
    (h.boundary_difference hb hn)

end Control

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
