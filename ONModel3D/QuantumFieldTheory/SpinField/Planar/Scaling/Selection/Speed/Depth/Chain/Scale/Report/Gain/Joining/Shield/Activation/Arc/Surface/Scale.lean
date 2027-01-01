module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Price
import Mathlib.Tactic.Ring

/-! A physical table at its narrowest available width supplies the entire analytic family at larger widths without changing the spherical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Real (exp)
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η a : Wide} {s t : ℝ}

variable {V : ℝ → Label I Z → Graph → ℝ} {k : Graph → ℝ}
    {R : ℝ → Table.Map (State I Z M n)}

def relax (η a : Wide) (w : State I Z M n) :=
  exp (-(max 0 (a.val-η.val)) * size F (1/(n:ℝ)) w.2.val)

theorem relax_measurable (η a : Wide) :
    Measurable (relax (M := M) (I := I) (Z := Z) (n := n) η a) :=
  ((((size_measurable F _).comp (measurable_subtypeVal.comp measurable_snd))).const_mul _).exp

theorem relax_le (η a : Wide) (w : State I Z M n) : |relax η a w| ≤ 1 := by
  rw [relax,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_left ..)) (size_nonneg ..))

def lift (η a : Wide) : Table.Map (State I Z M n) →L[ℝ] Table.Map (State I Z M n) :=
  N.pull id (relax η a) measurable_id (relax_measurable η a) zero_le_one (relax_le η a)

theorem lift_value (ha : η.val ≤ a.val) (f : Table.Map (State I Z M n)) (w : State I Z M n) :
    charge a w * lift η a f w = charge η w * f w := by
  have h₀ : charge a w * relax η a w = charge η w := by
    rw [charge,charge,price,price,relax,max_eq_right (sub_nonneg.mpr ha),
      mul_assoc _ (exp _),← Real.exp_add]
    congr 2
    ring
  have he : lift η a f w = relax η a w * f w := rfl
  exact (congrArg (charge a w * ·) he).trans
    ((mul_assoc _ _ _).symm.trans (congrArg (· * f w) h₀))

def Reads (η : Wide) (R : ℝ → Table.Map (State I Z M n)) (t : ℝ)
    (k : Graph → ℝ) (V : ℝ → Label I Z → Graph → ℝ) : Prop :=
  ∀ᶠ z in 𝓝 t, ∀ w, charge η w * R z w = k w.2.val * V z w.1 w.2.val

theorem Reads.widen (h : Reads η R t k V) (ha : η.val ≤ a.val) :
    Reads a (lift η a ∘ R) t k V := by
  filter_upwards [h] with z hz w
  exact (lift_value ha (R z) w).trans (hz w)

theorem lift_analytic (h : AnalyticAt ℝ R t) (η a : Wide) :
    AnalyticAt ℝ (lift η a ∘ R) t :=
  ((lift η a).analyticAt _).comp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
