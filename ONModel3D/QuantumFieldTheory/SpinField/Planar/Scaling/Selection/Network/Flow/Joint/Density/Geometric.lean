module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Climb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Datum
import Mathlib.Tactic.Ring

/-! Each magnetic power is a scalar geometric progression on the
same real neighbourhood, independently of the chain length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Filter
open scoped Topology

variable {κ ι : Type} [Fintype ι] {F : Frame κ} {o : F.Tables} {u : Wide}
    {x : (ι → ℝ) → Table.Map F.Tone} {V : Family → ℝ}
    (hV : Steady F.cost F.period_pos o V) (m : ℕ)
    (hn : bounded ((F.couples o m).form V) 1 ≠ 0)
    (hb : |(F.finer m).val| * ‖bounded ((F.gauge hV m hn).form V) ()‖ < 1)

omit [Fintype ι] in
theorem gauge (hc : ∀ j, F.fee (F.gaugePair m j) ≤ F.bound) (z : ι → ℝ) :
    scalar o u x (F.gauge hV m hn) () z =
      Mark.datum o u x (F.gaugePair m 0) z / Mark.datum o u x (F.gaugePair m 1) z := by
  have he (j : Fin 2) : bounded ((F.couples o m).form (chart o u x z)) j =
      Mark.datum o u x (F.gaugePair m j) z := by
    rw [bounded_finite]
    change Weight.trim ((Weight.diagram F.ratio.val F.cost F.ratio.property F.cost_pos).pull
      (F.gaugePair m) .of_discrete) Weight.one (fun _ => 1) F.bound j *
        chart o u x z (F.gaugePair m j) = _
    rw [Weight.trim_one F.ratio.property F.cost_pos _ (by rw [abs_one,one_mul]; exact hc j),one_mul]
    rfl
  rw [scalar,Frame.gauge]
  erw [Symbol.through_form]
  exact congrArg₂ (· / ·) (he 0) (he 1)

variable (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

include hx h₀ in
theorem climb :
    ∀ᶠ z in 𝓝 (0 : ι → ℝ), ∀ n : ℕ,
      scalar o u x (F.climb hV m hn hb) n z =
        (F.finer m).val^n * scalar o u x (F.gauge hV m hn) () z ^ (n+1) := by
  have ha := (analytic o u hx h₀ (F.gauge hV m hn) ()).continuousAt
  have he : |(F.finer m).val| * ‖scalar o u x (F.gauge hV m hn) () 0‖ < 1 := by
    rw [scalar,chart,sheet_base o u h₀,hV u]
    rwa [bounded_finite] at hb
  filter_upwards [(continuousAt_const.mul ha.norm).eventually (gt_mem_nhds he)] with z hz
  intro n
  change powers (F.finer m).val (bounded ((F.gauge hV m hn).form (chart o u x z)) ()) n = _
  rw [bounded_finite]
  exact powers_apply hz n

include hx h₀ in
theorem geometric (h₁ : bounded ((F.couples o F.long).form V) 1 ≠ 0)
    (h₂ : |(F.finer F.long).val| * ‖bounded ((F.gauge hV F.long h₁).form V) ()‖ < 1) :
    ∀ᶠ z in 𝓝 (0 : ι → ℝ), ∀ n : ℕ,
      scalar o u x (F.geometric (F.climb hV F.long h₁ h₂) rfl) n z =
        (F.ratio.val^n)⁻¹ * scalar o u x (F.gauge hV F.long h₁) () z ^ n := by
  filter_upwards [climb hV F.long h₁ h₂ hx h₀] with z hz
  intro n
  unfold scalar at hz ⊢
  erw [Frame.geometric_form (F.climb hV F.long h₁ h₂) rfl]
  cases n with
  | zero => rw [ite_eq_left rfl,ite_eq_left rfl,mul_zero,add_zero,pow_zero,pow_zero,inv_one,mul_one]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _),ite_eq_right (Nat.succ_ne_zero _),zero_add,
      Nat.add_sub_cancel,hz,show (F.finer F.long).val = F.ratio.val⁻¹ from rfl,← inv_pow,
      pow_succ F.ratio.val⁻¹]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
