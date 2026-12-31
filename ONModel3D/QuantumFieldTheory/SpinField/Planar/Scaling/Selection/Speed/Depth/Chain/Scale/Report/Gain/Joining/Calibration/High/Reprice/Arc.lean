module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Move the reference sheet and every perturbation at a fixed width
to the larger cost, using the same bounded linear change of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Critical Network Network.Flow Network.Flow.Grade
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound diagram)
open Diagram (Graph)

variable {κ : Type} {F : Frame κ} {K a Δ : ℝ}

def tone (F : Frame κ) (ha : 1 ≤ a) : Table.Map F.Tone →L[ℝ] Table.Map F.Tone :=
  pullback id measurable_id (fun q => scalar a q.val.val)
    ((measurable_scalar a).comp (measurable_subtypeVal.comp measurable_subtypeVal))
    zero_le_one (fun _ => bounded ha _)

theorem slice (ha : 1 ≤ a) (o : F.Tables) (v : Width) :
    tone F ha (F.slice o v) = F.slice (raise ha o) v := by
  ext w
  rfl

theorem inject (ha : 1 ≤ a) (v : Width) (x : Table.Map F.Tone) :
    F.inject v (tone F ha x) = raise ha (F.inject v x) := by
  ext q
  change _ = scalar a q.2.val * F.inject v x q
  by_cases h : ∃ w, F.lay v w = q
  · obtain ⟨w,rfl⟩ := h
    unfold Frame.lay
    rw [F.inject_apply,F.inject_apply]
    rfl
  rw [F.inject_other _ _ h,F.inject_other _ _ h,mul_zero]

theorem put (ha : 1 ≤ a) (o : F.Tables) (v : Width) (x : Table.Map F.Tone) :
    F.put (raise ha o) v (tone F ha x) = raise ha (F.put o v x) := by
  rw [Frame.put,Frame.put,← slice,← map_sub,inject,map_add]

theorem response (ha : 1 ≤ a) (hK : 0 ≤ K) (o : F.Tables) (v : Width) (x : Table.Map F.Tone) :
    value (frame F ha hK).cost (frame F ha hK).period_pos
      ((frame F ha hK).put (raise ha o) v (tone F ha x)) v =
      weight a (value F.cost F.period_pos (discount ha (F.put o v x)) v) := by
  change value (a * F.cost) F.period_pos (F.put (raise ha o) v (tone F ha x)) v = _
  rw [put,value_raise]

variable [Fintype κ] {Q : FieldLaw 2} {k : Kit κ}
local notation "L" => Equator.Rigid.normalizedKernel Q

theorem base (h : Sound L Δ k F.protect F.ratio.val)
    (hb : Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram L Δ k F.ratio.val ω.2.val))
    (t : Network.Flow.Grade.Gain F (baseline F.period h F.cost_pos hb))
    (hp : Paid L Δ k F.protect F.ratio.val F.cost t.a) (hK : 0 ≤ K) :
    raise t.one t.sheet =
      High.sheet F.period h (frame F t.one hK).cost_pos (paid (F := F) (Q := Q) t.one hK hp) := by
  ext q
  let w := q.2.val
  let u := max 0 q.1.val
  have he : (t.a⁻¹)^total w * t.sheet q = plot L Δ k F.ratio.val w /
      load F.ratio.val F.cost u w := congrArg (fun z : F.Tables => z q) t.base
  have hl : load F.ratio.val (t.a * F.cost) u w =
      t.a^w.1 * load F.ratio.val F.cost u w := by rw [load,load,mul_pow]; ring
  change scalar t.a w * t.sheet q =
    t.a^count w.2 * plot L Δ k F.ratio.val w / load F.ratio.val (t.a*F.cost) u w
  rw [hl,eq_div_iff (mul_pos (pow_pos (one_pos.trans_le t.one) _)
    (load_pos h.pos F.cost_pos u w)).ne']
  rw [eq_div_iff (load_pos h.pos F.cost_pos u w).ne'] at he
  rw [← he]
  linear_combination t.sheet q * load F.ratio.val F.cost u w * identity t.one w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
