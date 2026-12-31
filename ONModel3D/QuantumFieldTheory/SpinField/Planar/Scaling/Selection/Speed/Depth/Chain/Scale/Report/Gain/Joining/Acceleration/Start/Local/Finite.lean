module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Sum

/-! Finite linear combinations retain the registered position when tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

namespace Row

variable {C D : ℝ}

theorem add_eval (P : Row F u r X C) (Q : Row F u r X D)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((P.add Q).run w) f = N.eval _ (P.run w) f + N.eval _ (Q.run w) f := by
  simp only [add,map_add,_root_.add_apply]

theorem scaleBy_eval (P : Row F u r X C) (c : ℝ)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((P.scaleBy c).run w) f = c * N.eval _ (P.run w) f := by
  simp only [scaleBy,map_smul,_root_.smul_apply,smul_eq_mul]

variable {ι : Type} [Fintype ι] {c : ι → ℝ} (P : ∀ i, Row F u r X (c i))

def total : Row F u r X (∑ i, c i) := sum P (hasSum_fintype c)

theorem total_eval (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((total P).run w) f = ∑ i, N.eval _ ((P i).run w) f :=
  (eval_sum P (hasSum_fintype c) w f).trans (tsum_fintype _)

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
