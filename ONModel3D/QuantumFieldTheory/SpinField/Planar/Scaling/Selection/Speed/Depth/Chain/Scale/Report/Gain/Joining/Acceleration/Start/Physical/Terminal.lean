module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Series

/-! Identify the centered terminal transition with the weighted sum of all physical directions. The subtraction of the disconnected observation is included. -/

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

def column (S : F.Quantity o (Fin F.ends.count × Fin d)) (W : Values) (z : Fin d → ℝ) :
    Transfer.Vector F :=
  fun i => ∑ j, z j * S.form W (i,j)

theorem term (ht : Terminal F F.bound P) (n : ℕ) (j : Fin d) :
    (1/2:ℝ)^n * (integrand S hS).form W ((P.1,P.2,j),n) =
      (1/2:ℝ)^n * ∑ i, S.form W (i,j) * Transfer.connected F W W P.1 P.2 i n := by
  rw [integrand_form S hS ht,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (1/2:ℝ)^n * F.swell n = (F.ratio.val^3)^(n+1) := by
    rw [Frame.swell,← mul_assoc,← mul_pow,div_mul_cancel₀ _ two_ne_zero,one_pow,one_mul,pow_mul]
  rw [Transfer.connected,← he]
  unfold Transfer.shoot Frame.limb
  dsimp only [Room.tag]
  ring

theorem terminal (hs : Sums S hS W) (ht : Terminal F F.bound P) :
    Transfer.plain F W W (column S W z) P.1 P.2 =
      ∑ j, z j * (F.insert S hS).form W (P.1,P.2,j) := by
  have he := hasSum_sum (s := Finset.univ) fun j _ =>
    (hs (P.1,P.2,j)).mul_left (z j)
  rw [Transfer.plain,← he.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [term S hS ht,column,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
