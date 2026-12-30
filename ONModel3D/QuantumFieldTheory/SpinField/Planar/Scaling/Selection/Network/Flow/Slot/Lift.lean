module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Wave

/-! Pass between weakly bounded rows of stationary coefficients and analytic bounded lines, preserving all prescribed zeros. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ
open BoundedContinuousFunction
open scoped Classical

namespace Grid

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : ι → MvPowerSeries ι ℝ) (M : ℕ)

def scalar (x : (ι → ℝ) → Line ℝ) (n : ℤ) : Separated.Quotient F M :=
  sample F M (fun z => x z n)

def vector (x : (ι → ℝ) → (κ → ℝ)) (i : κ) : Separated.Quotient F M :=
  sample F M (fun z => x z i)

def rows (x : (ι → ℝ) → Line (κ → ℝ)) (n : ℤ) : κ → Separated.Quotient F M :=
  vector F M (fun z => x z n)

theorem bounded {x : (ι → ℝ) → Line ℝ} (hx : AnalyticAt ℝ x 0) :
    WeakBound (scalar F M x) := by
  refine weakBound_sample F M hx (fun n => evalCLM ℝ n) (fun n => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => ?_)
  rw [one_mul]
  exact w.norm_coe_le_norm n

omit [DecidableEq ι] in
theorem entry_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : (ι → ℝ) → Line E} (hx : AnalyticAt ℝ x 0) (n : ℤ) :
    AnalyticAt ℝ (fun z => x z n) 0 :=
  ((evalCLM ℝ n : Line E →L[ℝ] E).analyticAt _).comp hx

omit [DecidableEq ι] in
theorem index_analytic {x : (ι → ℝ) → (κ → ℝ)} (hx : AnalyticAt ℝ x 0) (i : κ) :
    AnalyticAt ℝ (fun z => x z i) 0 :=
  ((ContinuousLinearMap.proj i : (κ → ℝ) →L[ℝ] ℝ).analyticAt _).comp hx

theorem lift {d : ℤ → κ → Separated.Quotient F M} (h : ∀ i, WeakBound fun n => d n i) :
    ∃ x : (ι → ℝ) → Line (κ → ℝ), AnalyticAt ℝ x 0 ∧ rows F M x = d ∧
      ∀ n, d n = 0 → ∀ z, x z n = 0 := by
  choose y hy hv hz using fun i => (h i).lift
  let L (i : κ) := Line.move 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (Pi.single i 1 : κ → ℝ))
  let x (z) := ∑ i, L i (y i z)
  have he (z) (n) (i) : x z n i = y i z n := by
    change evalCLM ℝ n (∑ j, L j (y j z)) i = _
    rw [map_sum,Finset.sum_apply]
    have hl (j) : evalCLM ℝ n (L j (y j z)) i = y j z n * (Pi.single j 1 : κ → ℝ) i := by
      change y j z (n-0) * (Pi.single j 1 : κ → ℝ) i = _
      rw [sub_zero]
    simp [hl,Pi.single_apply]
  refine ⟨x,Finset.analyticAt_fun_sum _ (fun i _ => ((L i).analyticAt _).comp (hy i)),?_,?_⟩
  · funext n i
    simp only [rows,vector,he,hv]
  · intro n hn z
    funext i
    exact (he z n i).trans (hz i n (congrFun hn i) z)

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
