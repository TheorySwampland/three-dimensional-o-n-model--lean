module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkBalance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reprice

/-! Price transport on all bounded tests gives the exact change of width of the normal measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Precision.Seed (Bare)
open scoped NNReal

variable {η θ : Wide} {t : ℝ} {s : ℝ≥0}

theorem natural (D : Bare F u r X η θ K)
    (h : ∀ {a b : Wide}, η.val ≤ a.val → η.val ≤ b.val →
      ∀ (n : ℕ) (w : Fiber F u r X) (f g : Table.Map (Site × Fiber F u r X)),
        (∀ y, Slot.price F a.val y.2.val * f y = Slot.price F b.val y.2.val * g y) →
        Slot.price F a.val w.val * N.eval _ (D.run a n w) f =
          Slot.price F b.val w.val * N.eval _ (D.run b n w) g) :
    D.Natural := by
  intro a b ha hab _ i w
  apply N.ext
  intro f
  rw [Bare.reprice,N.eval_push,map_smul,_root_.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ (Slot.price_pos F b.val w.val).ne'
  rw [← mul_assoc,price_damp,sub_sub_cancel]
  apply h (ha.trans hab) ha
  intro y
  rw [N.pull_apply,id_eq,← mul_assoc,price_damp,sub_sub_cancel]

theorem Shell.natural {B : ℝ → Shell.Operator}
    (e : Shell.Expansion B K s t) (hs : 0 < s) (h : ∀ x, Shell.Law F u r η (B x))
    (hw : η.val < θ.val) (hK : 1 ≤ K) (X : Finset Site) :
    (Shell.bare e hs h hw hK X).Natural :=
  Transfer.natural _ (Shell.kernel_balance e hs h hw hK)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
