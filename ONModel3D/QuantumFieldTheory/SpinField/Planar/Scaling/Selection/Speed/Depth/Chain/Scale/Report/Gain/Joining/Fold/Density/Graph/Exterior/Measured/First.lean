module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Range
import Mathlib.Tactic.Abel

/-! The first cut is taken on the physical field. The surviving output sees precisely the part of the exterior still beyond the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (erase packet)
open Touch (through rear)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ) [Fintype κ] (b : Book κ)
    (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    (U : Sphere → Space J →ₗ[J] J) (g : Sphere) (X : Space J)


theorem isolate (T : ℕ) :
    total F U (resize F.ratio g) T X =
      total F U (resize F.ratio g) T (erase b L G g X) +
      current F b G U g T ⬝ᵥ (fun i => rear b L g i X) := by
  rw [current,← Matrix.dotProduct_mulVec,Reconcile.Dynamic.erase,map_sub,map_sum]
  rw [sub_add_eq_add_sub]
  symm
  apply sub_eq_of_eq_add
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

def remainder (T n : ℕ) : J :=
  total F U (sphere F.ratio g n) (T-n) (through F b L G g n X)

theorem first (n T : ℕ) :
    total F U (sphere F.ratio g n) (T+1) (through F b L G g n X) =
      masked F b L G U g X n +
        current F b G U (sphere F.ratio g n) T ⬝ᵥ crest F b L G g X n +
      total F U (sphere F.ratio g (n+1)) T (through F b L G g (n+1) X) := by
  rw [total_step,LinearMap.add_apply,isolate F b L G,following]
  have hs : through F b L G g (n+1) X =
      erase b L G (sphere F.ratio g n) (through F b L G g n X) := rfl
  rw [hs]
  rw [add_comm (total F U _ T _) (_ ⬝ᵥ _),← add_assoc]
  rfl

theorem decompose (T : ℕ) :
    total F U g T X = ∑ n ∈ range T, (masked F b L G U g X n +
      current F b G U (sphere F.ratio g n) (T-(n+1)) ⬝ᵥ crest F b L G g X n) := by
  let f := remainder F b L G U g X T
  have hf : f 0 = total F U g T X := by
    unfold f remainder
    rw [origin,Nat.sub_zero]
    rfl
  have ht : f T = 0 := by simp [f,remainder,total]
  rw [← hf,← sub_zero (f 0),← ht,← sum_range_sub' f]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  have he : T-n = T-(n+1)+1 := by omega
  unfold f remainder
  rw [he,first,add_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
