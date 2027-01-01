module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Refine

/-! After the possible magnetic refinement every scalar insertion at a sound location reads the original frame quantity. -/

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

open Network.Flow.Joint.Density (unchanged_form changed_form)

theorem density_form (hs : Sums S hS W) (h : SoundAt F T F.bound P)
    (L : Table.Map ℕ) (M : F.Quantity o ℕ) (hM : M.weight = Weight.one)
    (hL : ∀ n, L n = M.form W n) :
    Transfer.localValue F T W W (column S W z) (D.form W) L P.1 P.2 =
      ∑ j, z j * (F.refined T.finer (F.finer T.finer).val (O T.depth) M hM).form W
        (P.1,P.2,j) := by
  have hw := Joint.Density.opened_weight (E₀ := F.insert S hS) rfl D hD T.depth
  rw [Transfer.localValue]
  split
  · rename_i ht
    rw [opened S hS z D hD hs h.bound (h.untouched ht)]
    exact Finset.sum_congr rfl fun j _ => congrArg (z j * ·)
      (unchanged_form (E := O T.depth) M hM hw h W j ht).symm
  rename_i ht
  have he := opened S hS z D hD hs h.bound (h.changed ht)
  dsimp only at he
  rw [he,hL,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [changed_form (E := O T.depth) M hM hw h W j ht]
  ring

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
