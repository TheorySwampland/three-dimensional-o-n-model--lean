module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop

/-! A measurable family of bounded normal functionals acts on diagram measures by transposition. This requires measurability against each table only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open Letter.Period.Magnetic (N normal)
open MeasureTheory

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {B : ℝ}

structure Channel (Ω Λ : Type) [MeasurableSpace Ω] [MeasurableSpace Λ] (B : ℝ) where
  run : Ω → N Λ
  test : ∀ f, Measurable fun w => N.eval Λ (run w) f
  nonneg : 0 ≤ B
  cost : ∀ w, ‖run w‖ ≤ B

namespace Channel

variable (K : Channel Ω Λ B)

theorem point_bound (f : Table.Map Λ) (w : Ω) :
    ‖N.eval Λ (K.run w) f‖ ≤ B * ‖f‖ :=
  (N.eval Λ (K.run w)).le_of_opNorm_le (K.cost w) _

def testTable (f : Table.Map Λ) : Table.Map Ω :=
  Table.ofBound _ (K.test f) (B * ‖f‖) (K.point_bound f)

theorem test_bound (f : Table.Map Λ) : ‖K.testTable f‖ ≤ B * ‖f‖ :=
  (Table.norm_le (mul_nonneg K.nonneg (norm_nonneg _))).mpr (K.point_bound f)

def act : Table.Map Λ →L[ℝ] Table.Map Ω :=
  LinearMap.mkContinuous
    { toFun := K.testTable
      map_add' := fun f g => Table.ext fun w => map_add (N.eval Λ (K.run w)) f g
      map_smul' := fun c f => Table.ext fun w => map_smul (N.eval Λ (K.run w)) c f }
    B K.test_bound

theorem normal_act (μ : N Ω) : (N.eval Ω μ).comp K.act ∈ normal Λ := by
  intro f C hC hf ht
  apply μ.property _ (B*C) (mul_nonneg K.nonneg hC)
  · exact fun i => (K.test_bound (f i)).trans (mul_le_mul_of_nonneg_left (hf i) K.nonneg)
  exact fun w => (K.run w).property f C hC hf ht

def push : N Ω →L[ℝ] N Λ := N.transfer K.act K.normal_act

theorem bound : ‖K.push‖ ≤ B :=
  (N.norm_transfer_le _ _).trans (ContinuousLinearMap.opNorm_le_bound _ K.nonneg K.test_bound)

theorem push_dirac (w : Ω) : K.push (N.dirac w) = K.run w :=
  N.ext fun _ => rfl

theorem push_eval (μ : N Ω) (f : Table.Map Λ) :
    N.eval Λ (K.push μ) f = N.eval Ω μ (K.testTable f) := rfl

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
