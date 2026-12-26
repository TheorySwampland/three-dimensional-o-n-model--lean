module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly.Comparison

/-! The uniform conditional bound obtained by paying the total expense under the common exterior law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly

open MeasureTheory Filter PhaseDiagram
open Outer (Table)
open Schedule (size level width cutoff factor copies)
open Exchange (Cost)
open Closure (p slack power)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {P : Table N V E} {D F C CL t : ℝ} {d : V → ℝ}


theorem local_bound (A : Cost N D) (hN : 10 ≤ N.val) (hD : 0 ≤ D) :
    Prism.Local A := by
  obtain ⟨F,hF,hf⟩ := prepared D
  obtain ⟨CL,hCL,he⟩ := tested D
  obtain ⟨B,hB,hp⟩ := Experiment.prediction D CL hD hCL
  have hv := valid hCL hB hf he hp
  obtain ⟨U,hU,hi⟩ := inside A hD hCL hB F
  intro C hC
  obtain ⟨G,hG,hg⟩ := Expense.bound hN hD hC hF
  obtain ⟨T,hT,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hv.and hg)
  refine ⟨U*G,by positivity,T,hT,?_⟩
  intro t ht htt _ l hl V E _ _ _ P hn hs hP
  obtain ⟨hw,hx⟩ := hh (show t ∈ Set.Ioo 0 T from ⟨ht,htt⟩)
  obtain ⟨hy,hz⟩ := hx P hn hs hP
  let L := (1+|Real.log t|) * copies t * size t ^ 4
  refine ⟨fun d => U*L * Expense.amount P F D t d,hy.const_mul (U*L),?_,
    hi P hw hn hs hl⟩
  rw [integral_const_mul,mul_assoc U L,mul_assoc U G,mul_assoc U (G*t^power)]
  exact mul_le_mul_of_nonneg_left hz hU.le

theorem free (hN : 10 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) := by
  obtain ⟨A⟩ := Exchange.costs N (6*β)
  exact (local_bound A hN (by positivity)).free hN hβ hz

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly
end
