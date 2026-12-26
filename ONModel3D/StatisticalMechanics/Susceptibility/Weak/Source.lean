module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Trial

/-! The source of a site in the weak-field strip. The short displacements
carry the small coefficient. The background second moment covers the
remaining displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open Finset
open PhaseDiagram.Threshold (Side Cube)
open Window (radius)
open Annulus (width)
open Parameter (ε v)

variable {N : ℕ+} {β s A : ℝ} {n a : ℕ} {L : Side}

namespace Trial

variable (P : Trial N β s n a L)

theorem weight_near {x : Cube L} (hx : x ∈ P.outer) (y : Cube L) (hy : radius (y-x) < a) :
    P.weightAt y = ε s := by
  have := P.nz
  exact Profile.strip_weak P.period (ε s) x hx y hy

theorem weight_le {x : Cube L} (hx : x ∈ P.outer) (y : Cube L) :
    P.weightAt y ≤ ε s + (radius (y-x) : ℝ)^2 / (a : ℝ)^2 := by
  rcases lt_or_ge (radius (y-x)) a with hy | hy
  · rw [P.weight_near hx y hy]
    exact le_add_of_nonneg_right (by positivity)
  have ha : 0 < (a : ℝ) := by exact_mod_cast P.a_pos
  refine (P.weight (y 0)).2.trans (le_add_of_nonneg_of_le P.scale.ε_pos.le ?_)
  rw [one_le_div (sq_pos_of_pos ha)]
  exact pow_le_pow_left₀ ha.le (by exact_mod_cast hy) 2

theorem source_le {x : Cube L} (hx : x ∈ P.outer) :
    P.graph.source P.weightAt x ≤ ε s * (∑ z, P.K z) +
      (∑ z, (radius z:ℝ)^2 * P.K z) / (a:ℝ)^2 := by
  rw [Frame.source, ← P.row x, ← Torus.sum_translate x (fun z => (radius z:ℝ)^2 * P.K z),
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  refine (mul_le_mul_of_nonneg_right (P.weight_le hx y) (Probe.K_nonneg P.graph x y)).trans_eq ?_
  rw [P.shift, add_mul, div_mul_eq_mul_div]

end Trial

variable {P : Trial N β s n a L}

theorem source_bound (hs : Small P A) {x : Cube L} (hx : x ∈ P.outer) :
    P.graph.source P.weightAt x ≤ (A+2) * s * (width s / (a:ℝ))^2 := by
  have he := P.scale.weak a P.lower P.upper
  have hpos := zero_le_one.trans P.scale.one_le
  refine (P.source_le hx).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hs.mass P.scale.ε_pos.le
  have h2 := h1.trans (mul_le_mul_of_nonneg_right he (by positivity))
  have h3 := div_le_div_of_nonneg_right hs.moment (sq_nonneg (a:ℝ))
  refine (add_le_add h2 h3).trans_eq ?_
  rw [div_pow]
  ring

theorem m_bound (hs : Small P A) {x : Cube L} (hx : x ∈ P.outer) :
    P.graph.m P.f x ≤ (A+2) * v s * s * (width s / (a:ℝ))^2 := by
  have hp (y : Cube L) : 0 ≤ P.weightAt y := P.nonneg (y 0)
  rw [Trial.f, Probe.m_row]
  have hm := (Probe.row_le_source P.graph hp x P.scale.v_pos.le).trans (source_bound hs hx)
  exact (mul_le_mul_of_nonneg_left hm P.scale.v_pos.le).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
end
