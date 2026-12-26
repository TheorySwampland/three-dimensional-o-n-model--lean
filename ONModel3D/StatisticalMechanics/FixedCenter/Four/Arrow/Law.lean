module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Definition

/-! Probability and moments of conserved arrows on a graph with arbitrary
nonnegative strengths, with no bound on their magnitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

omit [DecidableEq V] in
theorem Z_pos (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) : 0 < Z u v J t 1 :=
  mul_pos (Moderate.Coupling.tableSum_pos _)
    (zero_lt_one.trans_le (Moderate.Exchange.one_le_tableRatio hJ _ _))

omit [DecidableEq V] in
theorem hasSum_atom (u v : E → V) (J t : E → ℝ) : HasSum (atom u v J t) (Z u v J t 1) := by
  classical
  exact (Five.Angular.hasSum_term u v J t (zero_le_one : (0 : V → ℝ) ≤ 1)).congr_fun
    fun _ => by simp [Five.Angular.term]

theorem law_eq (u v : E → V) (J t : E → ℝ) (m : Flow E) :
    law u v J t m = atom u v J t m / Z u v J t 1 := by
  simp [law, mass, Five.Angular.term]

omit [Fintype V] [DecidableEq V] in
theorem atom_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (m : Flow E) :
    0 ≤ atom u v J t m :=
  XY.Current.sector_nonneg (Five.Angular.character u v) (A := Five.Angular.rate J t)
    (fun a => mul_nonneg (div_nonneg (hJ a.1) zero_le_two) (Real.exp_pos _).le) _ _

theorem law_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (m : Flow E) :
    0 ≤ law u v J t m := by
  rw [law_eq]
  exact div_nonneg (atom_nonneg u v hJ t m) (Z_pos u v hJ t).le

theorem hasSum_law (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    HasSum (law u v J t) 1 := by
  have hs := (hasSum_atom u v J t).div_const (Z u v J t 1)
  rw [div_self (Z_pos u v hJ t).ne'] at hs
  exact hs.congr_fun fun m => law_eq u v J t m

def moment (u v : E → V) (J t : E → ℝ) (f : Flow E → ℝ) :=
  Summable (fun m => law u v J t m * f m)

variable {f g : Flow E → ℝ}

theorem moment.hasSum (hf : moment u v J t f) :
    HasSum (fun m => law u v J t m * f m) (avg u v J t f) := Summable.hasSum hf

theorem moment.add (hf : moment u v J t f) (hg : moment u v J t g) :
    moment u v J t (fun m => f m + g m) :=
  ((hf.hasSum.add hg.hasSum).congr_fun fun _ => mul_add _ _ _).summable

theorem moment.sub (hf : moment u v J t f) (hg : moment u v J t g) :
    moment u v J t (fun m => f m - g m) :=
  ((hf.hasSum.sub hg.hasSum).congr_fun fun _ => mul_sub _ _ _).summable

theorem moment.const_mul (hf : moment u v J t f) (c : ℝ) :
    moment u v J t (fun m => c * f m) :=
  ((hf.hasSum.mul_left c).congr_fun fun _ => mul_left_comm _ _ _).summable

theorem moment.mul_const (hf : moment u v J t f) (c : ℝ) :
    moment u v J t (fun m => f m * c) :=
  ((hf.hasSum.mul_right c).congr_fun fun _ => (mul_assoc _ _ _).symm).summable

theorem moment.mono (hf : moment u v J t f) (h : ∀ m, |g m| ≤ |f m|) :
    moment u v J t g := by
  refine Summable.of_norm_bounded hf.hasSum.summable.norm fun m => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h m) (abs_nonneg _)

theorem avg_add (hf : moment u v J t f) (hg : moment u v J t g) :
    avg u v J t (fun m => f m + g m) = avg u v J t f + avg u v J t g :=
  ((hf.hasSum.add hg.hasSum).congr_fun fun _ => mul_add _ _ _).tsum_eq

theorem avg_sub (hf : moment u v J t f) (hg : moment u v J t g) :
    avg u v J t (fun m => f m - g m) = avg u v J t f - avg u v J t g :=
  ((hf.hasSum.sub hg.hasSum).congr_fun fun _ => mul_sub _ _ _).tsum_eq

theorem avg_const_mul (u v : E → V) (J t : E → ℝ) (c : ℝ) (f : Flow E → ℝ) :
    avg u v J t (fun m => c * f m) = c * avg u v J t f := by
  simp only [avg, ← tsum_mul_left, mul_left_comm c]

theorem avg_mul_const (u v : E → V) (J t : E → ℝ) (f : Flow E → ℝ) (c : ℝ) :
    avg u v J t (fun m => f m * c) = avg u v J t f * c := by
  simp only [avg, ← tsum_mul_right, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
