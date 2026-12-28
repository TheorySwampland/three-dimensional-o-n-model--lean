module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Normal
import Mathlib.Analysis.Analytic.Uniqueness

/-! Choose a normal axis on which the scalar germ is nonzero.
Splitting off one nonzero component of that axis gives explicit
analytic coordinates in the remaining dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Metric Set UniqueCFT.Rigidity.Hadamard
open scoped Topology

variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ}

theorem direction (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hn : ¬∀ᶠ x in 𝓝 0, f x = 0) :
    ∃ (v : ι → ℝ) (i : ι), v i ≠ 0 ∧ ¬∀ᶠ t : ℝ in 𝓝 0, f (t • v) = 0 := by
  obtain ⟨r,hr,ha⟩ := eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  obtain ⟨v,hv,hne⟩ := ((not_eventually.mp hn).and_eventually
    (eventually_mem_set.mpr (ball_mem_nhds (0 : ι → ℝ) hr))).exists
  have h : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv ((congrArg f (show v = 0 from funext h)).trans hz)
  obtain ⟨i,hi⟩ := h
  refine ⟨v,i,hi,fun he => hv ?_⟩
  have ht : AnalyticOnNhd ℝ (fun t : ℝ => f (t • v)) (Icc 0 1) := by
    intro t ht
    have hu : t • v ∈ ball (0 : ι → ℝ) r := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      rw [mem_ball,dist_zero_right] at hne
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hne
    exact (ha _ hu).comp (f := fun s : ℝ => s • v) (x := t)
      (analyticAt_id.smul analyticAt_const)
  have h₁ : f ((1:ℝ) • v) = 0 :=
    ht.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const
      isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) he (right_mem_Icc.mpr zero_le_one)
  rwa [one_smul] at h₁

variable [DecidableEq ι] (v : ι → ℝ) (i : ι)

abbrev Base (i : ι) := {j : ι // j ≠ i} → ℝ

def insert (z : Base i × ℝ) (j : ι) : ℝ :=
  (if h : j = i then 0 else z.1 ⟨j,h⟩) + z.2 * v j

def erase (x : ι → ℝ) : Base i × ℝ := (fun j => x j - x i * (v i)⁻¹ * v j,x i * (v i)⁻¹)

theorem analytic_insert : AnalyticAt ℝ (insert v i) 0 := by
  apply AnalyticAt.pi
  intro j
  unfold insert
  apply AnalyticAt.add _ (analyticAt_snd.mul analyticAt_const)
  by_cases h : j = i
  · simp only [dite_eq_left h]
    exact analyticAt_const
  simp only [dite_eq_right h]
  exact (coord (⟨j,h⟩ : {j : ι // j ≠ i})).comp_of_eq analyticAt_fst rfl

theorem analytic_erase : AnalyticAt ℝ (erase v i) 0 :=
  (AnalyticAt.pi fun j : {j : ι // j ≠ i} => (coord j.val).sub
    (((coord i).mul analyticAt_const).mul analyticAt_const)).prod ((coord i).mul analyticAt_const)

omit [Fintype ι] in
theorem insert_line (t : ℝ) : insert v i (0,t) = t • v := by
  ext j
  by_cases h : j = i <;> simp [insert,h]

omit [Fintype ι] in
theorem insert_zero : insert v i 0 = 0 := (insert_line v i 0).trans (zero_smul _ _)

omit [Fintype ι] in
theorem insert_erase (hi : v i ≠ 0) (x : ι → ℝ) : insert v i (erase v i x) = x := by
  ext j
  by_cases h : j = i
  · subst j
    simp [insert,erase,mul_assoc,hi]
  simp [insert,erase,h]

theorem normal_axis (hf : AnalyticAt ℝ f 0)
    (hn : ¬∀ᶠ t : ℝ in 𝓝 0, f (t • v) = 0) :
    ∃ m, coeff (f ∘ insert v i) m 0 ≠ 0 := by
  by_contra! hh
  apply hn
  have ha : AnalyticAt ℝ (f ∘ insert v i) (0,0) :=
    hf.comp_of_eq (analytic_insert v i) (insert_zero v i)
  simpa only [Function.comp_apply,insert_line] using zero_line ha hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
