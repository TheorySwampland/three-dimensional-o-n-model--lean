module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Exact

/-! Translate a support tag together with its graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}
open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift measurable_translate stack empty)
open Critical (Spacing)
variable {z : Site}
open Support (Carrier Fiber Space displace slide)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η θ : Wide} {B : ℝ} {k l m : ℕ} {X' Y' : Finset Site}

def carry (e : Register.shift z X = Y) (w : Token F u r X) : Token F u r Y :=
  ⟨(Register.shift z (tag w),translate (r • embed z) w.val.2),
    e ▸ Register.shift_subset z w.property.1,
    (slide (F := F) (u := u) (r := r) (X := tag w) (z := z) rfl
      ⟨w.val.2,w.property.2⟩).property⟩

theorem measurable_carry (e : Register.shift z X = Y) :
    Measurable (carry (F := F) (u := u) (r := r) e) :=
  (((measurable_of_countable (Register.shift z)).comp measurable_tag).prodMk
    ((measurable_translate _).comp (measurable_snd.comp measurable_subtypeVal))).subtype_mk

def relay (e : Register.shift z X = Y) : N (Token F u r X) →L[ℝ] N (Token F u r Y) :=
  N.reindex (carry e) (measurable_carry e)

theorem carry_tag (e : Register.shift z X = Y) (w : Token F u r X) :
    tag (carry e w) = Register.shift z (tag w) := rfl

theorem carry_chart (e : Register.shift z X = Y) (w : Token F u r X) :
    chart (carry e w) = slide e (chart w) := rfl

theorem carry_full (e : Register.shift z X = Y) (w : Token F u r X) : full (carry e w) = full w := by
  subst Y
  simp only [full,carry_tag,(Register.shift_injective z).eq_iff]

theorem relay_select (e : Register.shift z X = Y) (μ : N (Token F u r X)) :
    select F u r Y (relay e μ) = displace e (select F u r X μ) := by
  apply N.ext
  intro f
  simp only [select,relay,displace,N.eval_push,N.eval_reindex]
  exact congrArg (N.eval _ μ) (Table.ext fun _ => by
    simp only [N.pull_apply,N.pre_apply,carry_full,carry_chart])


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
