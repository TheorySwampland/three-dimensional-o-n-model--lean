module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Form

/-! At a finite inner slope the vertical line of the new analytic
factor is exactly the centered face polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Form

open Filter UniqueCFT.Rigidity
open scoped Topology

variable {ι : Type} [Fintype ι] {m : ℕ} {a : ι →₀ ℕ}
    {f : (ι → ℝ) × ℝ → ℝ} {D : (ι → ℝ) → ℝ}
    {x : ℕ → ι → ℝ} {t : ℕ → ℝ} (F : Form m a f)

def angular (a : ι →₀ ℕ) (c : ℝ) (z : (ι → ℝ) × ℝ) := (z.1,mono a z.1 * (c+z.2))

def next (c : ℝ) (z : (ι → ℝ) × ℝ) :=
  (∑ i, (c+z.2)^i.val * F.b i z.1) + (c+z.2)^(m+1) * F.u (angular a c z)

theorem analytic_angular (a : ι →₀ ℕ) (c : ℝ) : AnalyticAt ℝ (angular a c) 0 :=
  analyticAt_fst.prod (((mono_analytic a).comp_of_eq analyticAt_fst rfl).mul
    (analyticAt_const.add analyticAt_snd))

include F in
theorem angular_zero (c : ℝ) : angular a c 0 = 0 :=
  Prod.ext rfl (by change mono a 0 * (c+0) = 0; rw [F.center,zero_mul])

theorem analytic_next (c : ℝ) : AnalyticAt ℝ (F.next c) 0 := by
  have hv : AnalyticAt ℝ (fun z : (ι → ℝ) × ℝ => c + z.2) 0 := analyticAt_const.add analyticAt_snd
  refine AnalyticAt.add (Finset.analyticAt_fun_sum _ fun i _ => ?_)
    ((hv.pow _).mul (F.unit.comp_of_eq (analytic_angular _ _) (F.angular_zero c)))
  exact (hv.pow _).mul ((F.lower i).comp_of_eq analyticAt_fst rfl)

theorem decrease (c : ℝ) : ∃ j ≤ m, Hadamard.coeff (F.next c) j 0 ≠ 0 := by
  refine drop (F.analytic_next c) (b := fun i => F.b i 0) (c := c) F.selected F.leading ?_
  refine Eventually.of_forall fun t => ?_
  have h : angular a c (0,t) = 0 := Prod.ext rfl (by
    change mono a 0 * (c+t) = 0
    rw [F.center,zero_mul])
  rw [next,h,face_eval]

theorem inner_eq (c : ℝ) : (f ∘ angular a c) =ᶠ[𝓝 0]
    fun z => mono a z.1 ^ (m+1) * F.next c z := by
  have ht := (analytic_angular a c).continuousAt.tendsto
  rw [F.angular_zero c] at ht
  filter_upwards [ht.eventually F.value] with z hz
  rw [Function.comp_apply,hz]
  exact read_inner (fun i => F.b i z.1) (F.u (angular a c z)) (mono a z.1) (c+z.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Form
end
