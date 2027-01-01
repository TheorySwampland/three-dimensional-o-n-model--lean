module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Weight

/-! Only free parent positions use a signed correction. Occupied positions read the entire corrected kernel. -/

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

def kernel (y : I → A) :=
  ∏ i, if i ∈ M then (f i).mass (y i) - (g i).mass (y i) else (f i).mass (y i)

theorem kernel_empty : kernel (∅ : Finset I) f g = (Law.array f).mass := by
  funext y
  simp [kernel,Law.array]

theorem kernel_zero (h : M.Nonempty) : ∑ y, kernel M f g y = 0 := by
  obtain ⟨i,hi⟩ := h
  let a := fun i y => if i ∈ M then (f i).mass y - (g i).mass y else (f i).mass y
  change (∑ y : I → A, ∏ i, a i (y i)) = _
  rw [← Fintype.prod_sum (κ := fun _ : I => A) a]
  exact prod_eq_zero (mem_univ i) (by simp [a,hi,sum_sub_distrib,Law.total])

theorem kernel_cost
    (hf : ∀ i ∈ M, ∑ a, |(f i).mass a - (g i).mass a| ≤ K) :
    ∑ y, |kernel M f g y| ≤ K^M.card := by
  let a := fun i y => |if i ∈ M then (f i).mass y - (g i).mass y else (f i).mass y|
  simp only [kernel,Finset.abs_prod]
  rw [← Fintype.prod_sum (κ := fun _ : I => A) a]
  calc
    _ ≤ ∏ i, (if i ∈ M then K else 1) := by
      refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) fun i _ => ?_
      by_cases hi : i ∈ M
      · simp only [a,ite_eq_left hi]
        exact hf i hi
      simp only [a,ite_eq_right hi,abs_of_pos ((f i).positive _),Law.total,le_refl]
    _ = _ := by rw [← prod_filter]; simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
