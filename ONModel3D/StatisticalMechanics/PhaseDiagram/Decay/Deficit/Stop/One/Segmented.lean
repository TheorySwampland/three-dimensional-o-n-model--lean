module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Signs

/-! A uniform bound under the order and time multipliers pays every prefix and the square
sum of the projected increments on the terminal intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open Finset Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {ι V : Type} [Fintype V] [DecidableEq V] [Fintype ι]
  {K J m : ℕ} {site : Fin K → V} {Λ : Scale V}

local notation "E" => EuclideanSpace ℝ (Cell J K V)

namespace Mask

/-- The sum with a time and order multiplier. -/
def total (z : Mask K) (D : Fin K → E) : E :=
  WithLp.toLp 2 fun a => ∑ k, z.val k a.1.val * D k a

def before (K j : ℕ) : Mask K where
  val k _ := if k.val < j then 1 else 0
  le k r := by split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem before_sum (D : Fin K → Record K → E) (ξ : Record K) (j : ℕ) :
    (before K j).total (fun k => D k ξ) = Report.partialSum D j ξ := by
  ext a
  simp only [total,before,Report.partialSum,sum_filter,WithLp.ofLp_sum,Finset.sum_apply]
  exact sum_congr rfl fun k _ => by split_ifs <;> simp

end Mask

namespace Panel

variable (P : Panel site m J Λ ι)

/-- Keep the entire order for the estimate of the drift. -/
def block (D : Fin K → E) (i : ι) : E :=
  Report.trim {a | P.order i = a.1.val} (∑ k : Fin K with P.lo i ≤ k.val ∧ k.val < P.hi i, D k)

omit [Fintype ι] in
theorem block_le (D : Fin K → E) (i : ι) :
    ‖P.project i (∑ k : Fin K with P.lo i ≤ k.val ∧ k.val < P.hi i, D k)‖^2 ≤ ‖P.block D i‖^2 := by
  rw [block,project,Report.norm_trim,Report.norm_trim]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ P.cells i
  · have h : P.order i = a.1.val := (P.rank _ _ ha.1).symm
    rw [ite_eq_left ha,ite_eq_left (show a ∈ {a : Cell J K V | P.order i = a.1.val} from h)]
  · rw [ite_eq_right ha]
    split_ifs <;> positivity

theorem sum_block (D : Fin K → E) (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    ∑ i, z i • P.block D i = (P.mask z hz).total D := by
  ext a
  simp only [block,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,
    smul_eq_mul,Report.trim_apply,Set.mem_ofPred_eq,sum_filter,Mask.total,mask,sum_mul]
  rw [sum_comm (f := fun k i => (if P.during i k a.1.val then z i else 0) * D k a)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : P.order i = a.1.val
  · rw [ite_eq_left hi,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [during,hi,true_and]
    split_ifs <;> simp
  · simp [during,hi]

theorem segment_le (D : Fin K → E) {a : ℝ} (h : ∀ z : Mask K, ‖z.total D‖ ≤ a) :
    ∑ i, ‖P.project i (∑ k : Fin K with P.lo i ≤ k.val ∧ k.val < P.hi i, D k)‖^2 ≤ a^2 := by
  obtain ⟨z,hz,hs⟩ := signs univ (P.block D)
  rw [P.sum_block D z hz] at hs
  exact (sum_le_sum fun i _ => P.block_le D i).trans
    (hs.trans (pow_le_pow_left₀ (norm_nonneg _) (h _) 2))

end Panel

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
