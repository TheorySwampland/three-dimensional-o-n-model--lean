module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Core

/-! Join the two marked pieces into the specific path ending at v.
The other path is kept in the remaining graph. The single visit is
read with the actual time left in the graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange

open MeasureTheory NonGaussian.Bridge Chain
open Current.Twist.Row.Label
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} (x x' u v y : I)

private theorem join (hq : 0 ≤ q) (hu : q ≤ 1) :
    act (bare G v y) (act (bare G x y) (act (bare G x' u) (Z G))) q =
      Z G q * ENNReal.ofReal (Moment.attach G q x x' v u (fun r => q y - r y)) := by
  have he := Moment.rejoin_sum G {y} id x x' v u hq hu
  have hc : clock q {y} id = fun r => q y - r y := by
    funext r
    simp only [clock,Finset.sum_singleton,id_eq]
  rw [hc,Finset.sum_singleton,id_eq] at he
  rw [act_comm (bare G v y) (bare G x y) (measurable_act _ (measurable_Z G)),
    Chain.Site.bare_flip G v y (measurable_act _ (measurable_Z G)),
    act_comm (bare G y v) (bare G x' u) (measurable_Z G)]
  exact he

private theorem expand (hq : 0 ≤ q) (hu : q ≤ 1) :
    Signed.lift G (Arrival.four G x x' y u) q =
      act (bare G x y) (act (bare G x' u) (Z G)) q +
      act (bare G x' y) (act (bare G x u) (Z G)) q := by
  have he := Moment.two_seen G hq hu x x' y u
  simp only [Moment.bundle,add_zero] at he
  rw [add_comm (Occupation.unit x),act_comm (bare G x u) (bare G x' y) (measurable_Z G)] at he
  exact he

theorem time (hq : 0 ≤ q) (hu : q ≤ 1) :
    Chain.see G q v y (Arrival.four G x x' y u) =
      Visit.see G q x x' u v (fun r => q y - r y) := by
  let F := fun r : I → ℝ => q y - r y
  have hf (r : I → ℝ) (_ : 0 ≤ r) (hr : r ≤ q) : 0 ≤ F r := sub_nonneg.mpr (hr y)
  have h₁ : 0 ≤ Chain.see G q v y (Arrival.four G x x' y u) :=
    integral_nonneg fun _ => Arrival.four_nonneg ..
  have h₂ := Visit.see_nonneg G x x' u v hq hf
  have he : act (bare G v y) (Signed.lift G (Arrival.four G x x' y u)) q =
      Z G q * ENNReal.ofReal (Visit.see G q x x' u v F) := by
    let T a b := act (bare G a y) (act (bare G b u) (Z G))
    have ht : act (bare G v y) (Signed.lift G (Arrival.four G x x' y u)) q =
        act (bare G v y) (fun r => T x x' r + T x' x r) q :=
      Marks.congr _ hq fun _ hr hs => expand G x x' u y hr (hs.trans hu)
    rw [ht, act_add _ (measurable_act _ (measurable_act _ (measurable_Z G)))]
    unfold T
    rw [join G x x' u v y hq hu, join G x' x u v y hq hu, Visit.see,
      ENNReal.ofReal_add (Moment.attach_nonneg G x x' v u hq hf)
        (Moment.attach_nonneg G x' x v u hq hf),mul_add]
  rw [Signed.law_act G hq v y (Arrival.four_continuous G x x' y u)
    (fun _ => Arrival.four_nonneg ..)] at he
  have hr := ENNReal.mul_right_inj (Z_pos G q).ne' (Z_top G q) |>.mp he
  exact (ENNReal.ofReal_eq_ofReal_iff h₁ h₂).mp hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange
