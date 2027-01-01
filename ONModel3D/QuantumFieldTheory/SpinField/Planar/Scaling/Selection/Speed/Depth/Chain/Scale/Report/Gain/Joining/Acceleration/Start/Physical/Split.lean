module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Split

/-! Evaluate the signed split where the retained mark blocks the insertion. The contracted part is selected by the side of the marked sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Physical

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {q q' : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Filter MeasureTheory
open Network.Flow.Joint.Density (integrand integrand_form)
open Transfer (Values Pair Vector Dual)
open scoped Topology

variable {o : F.Tables} {d : ℕ} (S : F.Quantity o (Fin F.ends.count × Fin d))
    (hS : S.weight = Weight.one) {W : Values} (z : Fin d → ℝ)
    {P : Flow.Family × Flow.Sphere}

variable (D : F.Quantity o (Transfer.Pair F)) (hD : D.weight = Weight.one)
local notation "O" => F.opened (F.insert S hS) D hD

open Network.Flow.Joint.Density (blocked_form)

theorem blocked {j : Bool} (ha : Room.tag P ∈ F.blocked)
    (hp : Opening F F.bound (Opens F F.bound n) P)
    (hi : Room.tag P ∈ cond j F.interior F.interiorᶜ) :
    (∑ l, z l * (O (n+1)).form W (P.1,P.2,l)) =
      (∑ l, z l * (O n).form W ((F.dropped (Room.tag P)).1,P.2,l)) -
      ∑ b : Transfer.Pair F, D.form W b *
        ((∑ l, z l * (O n).form W (F.closed (cond j b.1 b.2) j (Room.tag P),P.2,l)) *
          W (F.closed (cond j b.2 b.1) (!j) (Room.tag P))) := by
  have he (l : Fin d) :=
    blocked_form (E₀ := F.insert S hS) D hD W l n rfl ha hp hi
  simp only [he,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  refine congrArg (_ - ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
