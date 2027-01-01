module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Split

/-! At every sound placement the recursive implementation opens exactly the same finite sequence of marks as the physical density. -/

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

theorem opened (hs : Sums S hS W) (h : 1 ≤ F.bound) (ho : Opens F F.bound n P) :
    Transfer.openValue F W (column S W z) (D.form W) n W P.1 P.2 =
      ∑ l, z l * (O n).form W (P.1,P.2,l) := by
  induction n generalizing P with
  | zero =>
    rw [Transfer.openValue,Frame.opened]
    exact terminal S hS z hs ho
  | succ n ih =>
    rw [Opens] at ho
    rw [Transfer.openValue]
    by_cases hb : Room.tag P ∈ F.blocked
    · rw [ite_eq_left hb] at ho
      rw [ite_eq_left hb,ih ho.dropNext]
      by_cases hi : Room.tag P ∈ F.interior
      · have ht : Room.tag P ∈ cond true F.interior F.interiorᶜ := hi
        rw [blocked S hS z D hD hb ho ht]
        refine congrArg (_ - ·) (Finset.sum_congr rfl fun b _ => ?_)
        rw [ite_eq_left hi]
        exact congrArg (fun x => D.form W b * (x * W (Transfer.secondary F b P.1 P.2)))
          (ih (ho.splitNext b.1 true ht))
      have ht : Room.tag P ∈ cond false F.interior F.interiorᶜ := hi
      rw [blocked S hS z D hD hb ho ht]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun b _ => ?_)
      rw [ite_eq_right hi,mul_comm (W _)]
      exact congrArg (fun x => D.form W b * (x * W (Transfer.primary F b P.1 P.2)))
        (ih (ho.splitNext b.2 false ht))
    rw [ite_eq_right hb] at ho
    rw [ite_eq_right hb,terminal S hS z hs ho]
    exact Finset.sum_congr rfl fun l _ => congrArg (z l * ·)
      (Joint.Density.unblocked (E₀ := F.insert S hS) D hD W l n rfl h hb).symm

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
