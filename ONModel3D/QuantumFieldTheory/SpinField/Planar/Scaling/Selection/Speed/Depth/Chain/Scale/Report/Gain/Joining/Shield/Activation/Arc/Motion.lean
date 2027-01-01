module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Kernel

/-! The differentiated physical table gives the velocity used by the reverse insertion, at every intermediate width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a : Wide} {B t : ℝ} {X : Finset Site} {D : Record F W η θ B X}
    {T : Wide → ℝ → Table.Map W}

def reading (T : Wide → ℝ → Table.Map W) (t : ℝ) : Reading W :=
  fun a => coeff t (T a)

structure Motion (D : Record F W η θ B X) (T : Wide → ℝ → Table.Map W) (t : ℝ) : Prop where
  analytic : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → AnalyticAt ℝ (T a) t
  step : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ w : W,
    ∀ᶠ z : ℝ in 𝓝 0, HasSum
      (fun i => z^i * N.eval _ (D.run a i w) (T a (t+z)))
      (deriv (fun u => T a u w) (t+z))

theorem Motion.velocity (h : Motion D T t) : D.Velocity (reading T t) := by
  intro a ha hb m w
  have hf := h.analytic a ha hb
  have hu := moving (D := D) (T := T) ha hb hf w
  have hv := measured hf (Table.eval w)
  refine congrFun (hu.unique hv ?_) m
  filter_upwards [kernel_value (D := D) ha hb w,h.step a ha hb w] with z hz he
  exact (hz (T a (t+z))).unique he

theorem Motion.initial (h : Motion D T t) (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) :
    reading T t a 0 = T a t :=
  zero (h.analytic a ha hb)

theorem unique {R S : Reading W} (hr : D.Velocity R) (hs : D.Velocity S)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (he : R a 0 = S a 0) (m : ℕ) : R a m = S a m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact he
    | succ m =>
      refine Table.ext fun w => ?_
      apply mul_left_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos m) : (0:ℝ) < _).ne'
      rw [← hr a ha hb,← hs a ha hb]
      exact sum_congr rfl fun i _ => by rw [ih (m-i) (by omega)]

theorem Motion.identify {R : Reading W} (h : Motion D T t) (hr : D.Velocity R)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (he : R a 0 = T a t) (m : ℕ) : R a m = coeff t (T a) m :=
  unique hr h.velocity ha hb (he.trans (h.initial ha hb).symm) m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
