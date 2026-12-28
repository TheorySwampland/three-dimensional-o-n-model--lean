module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Form

/-! In the outer chart all lower terms contain a positive power
of the slope. The remaining factor is a unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Form

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {a : ι →₀ ℕ}
    {f : (ι → ℝ) × ℝ → ℝ} {D : (ι → ℝ) → ℝ}
    {x : ℕ → ι → ℝ} {t : ℕ → ℝ} (F : Form m a f) (u : Crossing a x t)

def top (z : Option ι → ℝ) :=
  (∑ i, u.slope z ^ gap i * F.b i (u.base z)) + F.u (u.sheet z)

theorem analytic_top : AnalyticAt ℝ (F.top u) 0 := by
  refine AnalyticAt.add (Finset.analyticAt_fun_sum _ fun i _ => ?_)
    (F.unit.comp_of_eq u.analytic_sheet u.sheet_zero)
  exact (u.analytic_slope.pow _).mul ((F.lower i).comp_of_eq u.analytic_base u.base_zero)

theorem nonzero (hc : u.c * mono u.d 0 = 0) : F.top u 0 ≠ 0 := by
  have he (i : Fin m) : u.slope 0 ^ gap i * F.b i (u.base 0) = 0 := by
    rw [u.slope_zero hc,zero_pow (gap_pos _).ne',zero_mul]
  rw [top,Finset.sum_eq_zero (fun i _ => he i),zero_add,u.sheet_zero]
  exact F.leading

theorem outer_eq : (f ∘ u.sheet) =ᶠ[𝓝 0] fun z => (u.sheet z).2^(m+1) * F.top u z := by
  have ht := u.analytic_sheet.continuousAt.tendsto
  rw [u.sheet_zero] at ht
  filter_upwards [ht.eventually F.value] with z hz
  rw [Function.comp_apply,hz,u.identity_sheet,read_outer]
  rfl

include F in
theorem outer (hD : Prepared D) (hx : Tendsto x atTop (𝓝 0))
    (hc : u.c * mono u.d 0 = 0) :
    Solved (fun z : (ι → ℝ) × ℝ => D z.1 * f z) (fun n => (x n,t n)) := by
  refine (u.pull hx).finish (by simp [Module.finrank_prod]) ?_
  have ht := (u.prepared_last.pow (m+1)).mul
    (Prepared.unit (F.analytic_top u) (F.nonzero u hc))
  exact (hD.subst u.analytic_base u.base_zero u.prepared_base).mul (ht.congr (F.outer_eq u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Form
end
