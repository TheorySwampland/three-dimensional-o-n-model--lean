module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift

/-! Use the conditional average only to put the fine vector on the finite input box of the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) {H V : Layers A}


def evaluate (z : Letters A) (s d : ℕ) (H : Layers A) : Hilbert q →ₗ[ℝ] Hilbert z where
  toFun X := (Hilbert.tests z).expand (box s)
    (vary hc hq s d (fun _ => H) fun y =>
      (Hilbert.sample q hq).average (box (combine s m)) y X)
  map_add' X Y := by
    have he : (fun y => (Hilbert.sample q hq).average (box (combine s m)) y (X+Y)) =
        (fun y => (Hilbert.sample q hq).average (box (combine s m)) y X) +
          (fun y => (Hilbert.sample q hq).average (box (combine s m)) y Y) :=
      funext fun _ => map_add _ _ _
    rw [he,map_add]
    simp only [Meet.Reading.Tests.expand,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a X := by
    have he : (fun y => (Hilbert.sample q hq).average (box (combine s m)) y (a • X)) =
        a • (fun y => (Hilbert.sample q hq).average (box (combine s m)) y X) :=
      funext fun _ => map_smul _ _ _
    rw [he,map_smul]
    simp only [Meet.Reading.Tests.expand,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sum,smul_smul]

theorem evaluate_expand (z : Letters A) (s d : ℕ) (H : Layers A)
    (f : Word A (combine s m) → ℝ) :
    evaluate hc hq z s d H ((Hilbert.tests q).expand (box (combine s m)) f) =
      (Hilbert.tests z).expand (box s) (vary hc hq s d (fun _ => H) f) := by
  change (Hilbert.tests z).expand _ (vary _ _ _ _ _ _) = _
  refine congrArg _ (congrArg _ (funext fun y => ?_))
  exact (Hilbert.sample q hq).average_expand subset_rfl f y

theorem evaluate_one (z : Letters A) (s d : ℕ) (H : Layers A) :
    evaluate hc hq z s d H (Hilbert.tests q).one =
      (if d = 0 then (1:ℝ) else 0) • (Hilbert.tests z).one := by
  rw [← Feedback.expand_one q (box (combine s m)),evaluate_expand]
  cases d with
  | zero =>
    have he : vary hc hq s 0 (fun _ => H) (fun _ => 1) = fun _ => 1 := by
      funext y
      rw [vary,Meet.Coefficient.identity]
      exact Law.mean_const _ 1
    rw [he,Feedback.expand_one,ite_eq_left rfl,one_smul]
  | succ d =>
    have he : vary hc hq s (d+1) (fun _ => H) (fun _ => 1) = 0 :=
      posterior_constant hc hq s d H
    rw [he,ite_eq_right (Nat.succ_ne_zero _),zero_smul]
    simp only [Meet.Reading.Tests.expand,Pi.zero_apply,zero_smul,sum_const_zero]

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
