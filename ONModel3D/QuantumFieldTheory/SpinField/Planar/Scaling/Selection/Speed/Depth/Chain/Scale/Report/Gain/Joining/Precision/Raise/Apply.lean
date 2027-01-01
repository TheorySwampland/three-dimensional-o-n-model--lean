module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Kernel

/-! Sum the full fine array against a signed parent table with exact zero and absolute bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open UniqueCFT.Report (Law)
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    (M : Finset I) (f g : I → Law A)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L R : J → I → Law A) (P : J → E)

def applyRows (y : I → A) :=
  ∑ j, kernel M (L j) (R j) y • P j

theorem apply_zero (h : M.Nonempty) : ∑ y, applyRows M L R P y = 0 := by
  unfold applyRows
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by rw [← sum_smul,kernel_zero M _ _ h,zero_smul]

theorem apply_total : ∑ y, applyRows ∅ L R P y = ∑ j, P j := by
  unfold applyRows
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_smul,kernel_empty,Law.total,one_smul]

theorem apply_cost (hf : ∀ j, ∀ i ∈ M, ∑ a, |(L j i).mass a - (R j i).mass a| ≤ K) :
    Activity.size (applyRows M L R P) ≤ K^M.card * Activity.size P := by
  refine (sum_le_sum (s := univ) fun y _ =>
    norm_sum_le (univ : Finset J) (fun j => kernel M (L j) (R j) y • P j)).trans ?_
  rw [sum_comm,Activity.size,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [norm_smul,Real.norm_eq_abs,← sum_mul]
  exact mul_le_mul_of_nonneg_right (kernel_cost M _ _ (hf j)) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
