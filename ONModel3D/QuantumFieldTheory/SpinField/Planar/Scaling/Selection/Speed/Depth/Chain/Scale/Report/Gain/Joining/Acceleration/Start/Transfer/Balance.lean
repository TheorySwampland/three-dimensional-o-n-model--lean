module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Kernel

/-! Width transport commutes with every Taylor coefficient of the registered shell. The output test may depend on the registered cell. -/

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

namespace Shell

open Start.Contact (entry leg Setup)
open scoped ENNReal

open scoped NNReal

variable {B : ℝ → Operator} {a₀ θ : Wide} {s : ℝ≥0} {t : ℝ}
    (e : Expansion B K s t) (hs : 0 < s) (h : ∀ x, Law F u r a₀ (B x))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K)

theorem test_balance {a b : Wide} {f g : Table.Map (Site × Fiber F u r X)}
    (he : ∀ y, Slot.price F a.val y.2.val * f y = Slot.price F b.val y.2.val * g y)
    (x : Site) (v : Flow.Family) (hv : Carrier F u r X v) :
    Slot.price F a.val v * test f x v = Slot.price F b.val v * test g x v := by
  have hh := he (x,⟨v,hv⟩)
  exact (congrArg (Slot.price F a.val v * ·) (test_eq f x hv)).trans
    (hh.trans (congrArg (Slot.price F b.val v * ·) (test_eq g x hv).symm))

theorem kernel_balance {a b : Wide} (ha : a₀.val ≤ a.val) (hb : a₀.val ≤ b.val)
    (n : ℕ) (w : Fiber F u r X) (f g : Table.Map (Site × Fiber F u r X))
    (he : ∀ y, Slot.price F a.val y.2.val * f y = Slot.price F b.val y.2.val * g y) :
    Slot.price F a.val w.val * N.eval _ ((bare e hs h hw hK X).run a n w) f =
      Slot.price F b.val w.val * N.eval _ ((bare e hs h hw hK X).run b n w) g := by
  rw [kernel_eval e hs h hw hK ha,kernel_eval e hs h hw hK hb,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split
  · exact (law_coeff e hs h n).agree w.property ‹_› ha hb _ _ (test_balance he (mark m w))
  rw [mul_zero,mul_zero]

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
