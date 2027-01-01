module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Majorant

/-! Project the full-domain reversal onto one active set before paying its price. Width schedules may differ across the two domains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

variable {U : Type} [MeasurableSpace U] {Y Z : Finset Site} {C : ℝ}
    (E : Record F U η θ C Z) (sites : W → Finset Site) (whereAt : U → Finset Site)
    (φ : U → W)

namespace Scope

open Precision.Shuffle (advance splitAt)
variable {D E sites whereAt φ} (s : Scope D E sites whereAt φ Y)
    {x : ℕ → N W} {y : ℕ → N U}

theorem compatible (h : ∀ l, Equivalent sites Y φ s.measurable (x l) (y l))
    (hd : D.closed) (he : E.closed) (n : ℕ) :
    Equivalent sites Y φ s.measurable (D.reverse x n) (E.reverse y n) := by
  simp only [Record.reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,splitAt,one_pow,one_smul]
  refine Equivalent.sum fun l hl => Equivalent.sum fun k hk => Equivalent.smul ?_ _
  have hm := mem_range.mp hk
  exact s.term h hd he l (by omega : k ≤ n) _

theorem project (h : ∀ l, Equivalent sites Y φ s.measurable (x l) (y l))
    (hd : D.closed) (he : E.closed) (hs : Measurable sites) (hv : Measurable whereAt) (n : ℕ) :
    D.activation x sites hs Y n =
      N.reindex φ s.measurable (E.activation y whereAt hv Y n) := by
  apply N.ext
  intro f
  rw [N.eval_reindex,activation,activation,part,part,N.eval_push,N.eval_push,s.compatible h hd he n]
  · refine congrArg _ (Table.ext fun w => ?_)
    simp only [N.pre_apply,N.pull_apply,id_eq,s.position]
  intro w hw
  have hn : sites w ≠ Y := fun hh => hw hh.subset
  rw [N.pull_apply,ite_eq_right hn,zero_mul]

theorem bound (h : ∀ l, Equivalent sites Y φ s.measurable (x l) (y l))
    (hd : D.closed) (he : E.closed) (hs : Measurable sites) (hv : Measurable whereAt)
    {K : ℝ} (hK : 1 ≤ K) (hy : ∀ i, ‖y i‖ ≤ K^(Z.card+i))
    (hn : Z.card ≤ n) :
    ‖D.activation x sites hs Y n‖ ≤ (E.majorant K^2)^n := by
  rw [s.project h hd he hs hv]
  refine ((N.reindex φ s.measurable).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (N.norm_reindex_le _ _)).trans
      ((E.active_bound y whereAt hv hK hy Y n).trans ?_))
  rw [← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (E.majorant_one hK) (by omega)

end Scope

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
