module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Finite

/-! On a line with no negative terms, a causal operator can be sampled by a finite prefix of its Taylor coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ Filter
open scoped Topology

namespace Grid

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : ι → MvPowerSeries ι ℝ) (M : ℕ) {x : (ι → ℝ) → Line (κ → ℝ)}
local notation "Z" => (ι → ℝ)
local notation "V" => (κ → ℝ)

theorem scalar_history {T : Z → Line V →L[ℝ] Line ℝ}
    {A : ℕ → Z → V →L[ℝ] ℝ}
    (hT : ∀ᶠ z in 𝓝 0, Causal (T z) (fun j => A j z))
    (hA : ∀ j, AnalyticAt ℝ (A j) 0)
    (hx : AnalyticAt ℝ x 0) (hc : ∀ n < 0, ∀ z, x z n = 0) :
    scalar F M (fun z => T z (x z)) =
      history (fun j => form F M (A j)) (rows F M x) := by
  funext n
  let v (j : ℕ) := fun z => A j z (x z (n - ((j:ℤ)+1)))
  have hv (j) : AnalyticAt ℝ (v j) 0 := analytic_apply (hA j) (entry_analytic hx _)
  have he : (fun z => T z (x z) n) =ᶠ[𝓝 0] fun z => ∑ j ∈ Finset.range n.toNat, v j z := by
    filter_upwards [hT] with z hz
    exact hz.finite _ (fun m hm => hc m hm z) n
  rw [scalar,congr F M he,sum F M _ hv,history]
  exact Finset.sum_congr rfl fun j _ => sample_form F M (hA j) (entry_analytic hx _)

theorem rows_history {T : Z → Line V →L[ℝ] Line V}
    {A : ℕ → Z → V →L[ℝ] V}
    (hT : ∀ᶠ z in 𝓝 0, Causal (T z) (fun j => A j z))
    (hA : ∀ j, AnalyticAt ℝ (A j) 0)
    (hx : AnalyticAt ℝ x 0) (hc : ∀ n < 0, ∀ z, x z n = 0) :
    rows F M (fun z => T z (x z)) =
      history (fun j => block F M (A j)) (rows F M x) := by
  funext n i
  let v (j : ℕ) := fun z => A j z (x z (n - ((j:ℤ)+1))) i
  have hv (j) : AnalyticAt ℝ (v j) 0 :=
    index_analytic (analytic_apply (hA j) (entry_analytic hx _)) i
  have he : (fun z => T z (x z) n i) =ᶠ[𝓝 0] fun z => ∑ j ∈ Finset.range n.toNat, v j z := by
    filter_upwards [hT] with z hz
    rw [hz.finite _ (fun m hm => hc m hm z) n,history,Finset.sum_apply]
    rfl
  rw [rows,vector,congr F M he,sum F M _ hv,history,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ =>
    congrFun (sample_block F M (hA j) (entry_analytic hx (n - ((j:ℤ)+1)))) i

theorem rows_constant {C : Z → V →L[ℝ] V} (hC : AnalyticAt ℝ C 0) (hx : AnalyticAt ℝ x 0) :
    rows F M (fun z => Line.move 0 (C z) (x z)) =
      block F M C ∘ rows F M x := by
  funext n
  simp only [rows,Line.move_apply,sub_zero,Function.comp_apply]
  exact sample_block F M hC (entry_analytic hx n)

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
