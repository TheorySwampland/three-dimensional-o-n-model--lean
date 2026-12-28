module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Pair
import Mathlib.Tactic.Ring

/-! Outer substitution. A single split of the crossing coordinate
makes the old monomial divisible by the new last variable, with
a quotient vanishing at the center. Repeated coordinate factors
are allowed on both sides of the split. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Crossing

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ℕ → ι → ℝ} {t : ℕ → ℝ}
    {a : ι →₀ ℕ} (u : Crossing a x t)

def base (z : Option ι → ℝ) (j : ι) : ℝ :=
  if j = u.i then z none * (u.c + z (some u.i)) else z (some j)

def sheet (z : Option ι → ℝ) : (ι → ℝ) × ℝ := (u.base z, mono u.b (u.base z) * z none)

def slope (z : Option ι → ℝ) : ℝ := (u.c + z (some u.i)) * mono u.d (u.base z)

theorem analytic_base : AnalyticAt ℝ u.base 0 := by
  apply AnalyticAt.pi
  intro i
  by_cases h : i = u.i
  · simp only [base,ite_eq_left h]
    exact (coord none).mul (analyticAt_const.add (coord (some u.i)))
  simp only [base,ite_eq_right h]
  exact coord (some i)

theorem base_zero : u.base 0 = 0 := by ext; simp [base]

theorem analytic_sheet : AnalyticAt ℝ u.sheet 0 :=
  u.analytic_base.prod (((mono_analytic u.b).comp_of_eq u.analytic_base u.base_zero).mul
    (coord none))

theorem sheet_zero : u.sheet 0 = 0 := Prod.ext u.base_zero (mul_zero _)

theorem analytic_slope : AnalyticAt ℝ u.slope 0 :=
  (analyticAt_const.add (coord (some u.i))).mul
    ((mono_analytic u.d).comp_of_eq u.analytic_base u.base_zero)

theorem slope_zero (hc : u.c * mono u.d 0 = 0) : u.slope 0 = 0 := by
  simpa only [slope,u.base_zero,Pi.zero_apply,add_zero] using hc

theorem identity_sheet (z : Option ι → ℝ) :
    mono a (u.sheet z).1 = (u.sheet z).2 * u.slope z := by
  have hh : u.base z u.i = z none * (u.c + z (some u.i)) := by simp [base]
  change mono a (u.base z) = mono u.b (u.base z) * z none * u.slope z
  rw [congrArg (fun b => mono b (u.base z)) u.factors,mono_add,mono_add,mono_single,hh,slope]
  ring

theorem prepared_base (i : ι) : Prepared (fun z => u.base z i) := by
  by_cases h : i = u.i
  · simp only [base,ite_eq_left h]
    apply (Prepared.coord none).mul
    by_cases hc : u.c = 0
    · simp only [hc,zero_add]
      exact Prepared.coord _
    exact Prepared.unit (analyticAt_const.add (coord (some u.i))) (by simpa using hc)
  simp only [base,ite_eq_right h]
  exact Prepared.coord _

theorem prepared_last : Prepared (fun z => (u.sheet z).2) :=
  ((Prepared.mono u.b).subst u.analytic_base u.base_zero u.prepared_base).mul
    (Prepared.coord none)

def point (n : ℕ) : Option ι → ℝ
  | none => u.e n
  | some i => if i = u.i then u.r n - u.c else x n i

theorem pull (hx : Tendsto x atTop (𝓝 0)) :
    Pull (fun n => (x n,t n)) u.point u.sheet id := by
  refine ⟨tendsto_id,tendsto_pi_nhds.mpr ?_,u.analytic_sheet,u.sheet_zero,?_⟩
  · rintro (_|i)
    · exact u.small
    by_cases h : i = u.i
    · simp only [point,ite_eq_left h,Pi.zero_apply]
      simpa only [sub_self] using u.limit.sub_const u.c
    simp only [point,ite_eq_right h]
    exact tendsto_pi_nhds.mp hx i
  filter_upwards [u.last,u.part] with n h₁ h₂
  have he : u.base (u.point n) = x n := by
    ext i
    by_cases h : i = u.i
    · subst i
      simp [base,point,h₂]
    simp [base,point,h]
  rw [sheet,he]
  exact Prod.ext rfl h₁.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Crossing
end
