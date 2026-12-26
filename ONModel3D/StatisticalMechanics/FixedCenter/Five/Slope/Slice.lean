module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Line
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Decay
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Division
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Bound

/-! Restrict a single angular partition function to one share coordinate,
leaving all other squared radii fixed. The normalization is independent
of that share. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Set MeasureTheory
open Angular (Z slope coeff)
open Split (Box)

local notation "U" => Set.Icc (0 : ℝ) 1

variable {V E : Type} [Fintype E] [DecidableEq V]

/-- Parameters common to a family of one-site conditional distributions. -/
structure Slice (V E : Type) [Fintype E] [DecidableEq V] where
  u : E → V
  v : E → V
  J : E → ℝ
  D : ℝ
  d : V → ℝ
  i : V
  net : Network u v J D
  box : Box d

namespace Slice

variable (S : Slice V E) {w : V → ℝ}

theorem complement (hw : w ∈ Icc 0 S.d) : S.d - w ∈ Icc 0 S.d :=
  ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩

theorem unit (hw : w ∈ Icc 0 S.d) : w ∈ Icc 0 1 := ⟨hw.1, hw.2.trans S.box.small⟩

theorem nonneg (hw : w ∈ Icc 0 S.d) {r : ℝ} (hr : r ∈ U) : 0 ≤ line S.d w S.i r :=
  (line_mem S.box hw S.i hr).1

variable [Fintype V]

/-- Single-layer partition on the unit share. -/
def part (t : E → ℝ) (w : V → ℝ) (r : ℝ) := Z S.u S.v S.J t (line S.d w S.i r)

/-- Logarithmic derivative in the unit-share coordinate. -/
def grad (t : E → ℝ) (w : V → ℝ) (r : ℝ) :=
  S.d S.i * slope S.u S.v S.J t (line S.d w S.i r) S.i

def series (t : E → ℝ) (w : V → ℝ) (c : ℝ) (n : ℕ) :=
  c * coeff S.u S.v S.J t w S.i n * S.d S.i ^ n

theorem part_pos (t : E → ℝ) (w : V → ℝ) (r : ℝ) :
    0 < S.part t w r := Angular.Z_pos S.net _ _

theorem part_cont (t : E → ℝ) (w : V → ℝ) : Continuous (S.part t w) :=
  (Angular.continuous_Z _ _ _ _).comp (line_cont _ _ _)

theorem grad_cont (t : E → ℝ) (w : V → ℝ) : Continuous (S.grad t w) :=
  ((Angular.continuous_slope S.net t S.i).comp (line_cont _ _ _)).const_mul _

theorem grad_le (hw : w ∈ Icc 0 S.d) {r : ℝ} (hr : r ∈ U) : S.grad 0 w r ≤ S.D ^ 2 / 2 := by
  have hx := line_mem S.box hw S.i hr
  exact (mul_le_of_le_one_left (Angular.slope_nonneg S.net 0 hx.1 S.i) (S.box.small S.i)).trans
    (Angular.slope_le S.net (S.unit hx) S.i)

theorem regular_part (t : E → ℝ) (hw : w ∈ Icc 0 S.d) :
    Regular (S.part t w) (fun r => S.grad t w r * S.part t w r) := by
  refine ⟨((S.grad_cont t w).mul (S.part_cont t w)).continuousOn, fun r hr => ?_⟩
  have hc : HasDerivWithinAt (fun x => S.d S.i * x) (S.d S.i) U r := by
    simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (S.d S.i)).hasDerivWithinAt (s := U)
  have hm : MapsTo (fun x => S.d S.i * x) U (Ici 0) :=
    fun _ hx => mul_nonneg (S.box.pos _).le hx.1
  have hz := Angular.deriv_Z S.net t hw.1 S.i (mul_nonneg (S.box.pos S.i).le hr.1)
  refine (hz.comp r hc hm).congr_deriv ?_
  unfold grad part line
  ring

theorem regular_scaled (t : E → ℝ) (hw : w ∈ Icc 0 S.d) (c : ℝ) :
    Regular (fun r => c * S.part t w r) (fun r => S.grad t w r * (c * S.part t w r)) := by
  simp_rw [mul_left_comm (S.grad t w _) c]
  exact (S.regular_part t hw).scale c

theorem series_sum (t : E → ℝ) (hw : w ∈ Icc 0 S.d) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun n => S.series t w c n * r ^ n) (c * S.part t w r) := by
  refine ((Angular.hasSum_coeff S.net t hw.1 S.i
    (mul_nonneg (S.box.pos S.i).le hr)).mul_left c).congr_fun fun n => ?_
  simp only [series, mul_pow, mul_assoc]

theorem expansion (t : E → ℝ) (hw : w ∈ Icc 0 S.d) {c : ℝ} (hc : 0 ≤ c) :
    Expansion (S.series t w c) (fun x => c * S.part t w x)
      (fun x => S.grad t w x * (c * S.part t w x)) := by
  refine ⟨fun n => mul_nonneg (mul_nonneg hc (Angular.coeff_nonneg S.net t hw.1 S.i n))
    (pow_nonneg (S.box.pos _).le _), fun r hr => S.series_sum t hw c hr.1, fun r hr => ?_⟩
  have he := Angular.hasSum_deriv S.net t hw.1 S.i (mul_nonneg (S.box.pos S.i).le hr.1)
  have hh := he.mul_left (c * S.d S.i)
  rw [grad, part, line, show S.d S.i * slope S.u S.v S.J t (Function.update w S.i (S.d S.i * r)) S.i *
      (c * Z S.u S.v S.J t (Function.update w S.i (S.d S.i * r))) =
      c * S.d S.i * (slope S.u S.v S.J t (Function.update w S.i (S.d S.i * r)) S.i *
        Z S.u S.v S.J t (Function.update w S.i (S.d S.i * r))) by ring]
  refine hh.congr_fun fun n => ?_
  cases n with
  | zero => simp
  | succ n => rw [series, Nat.succ_sub_one, mul_pow, pow_succ]; ring

end Slice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
