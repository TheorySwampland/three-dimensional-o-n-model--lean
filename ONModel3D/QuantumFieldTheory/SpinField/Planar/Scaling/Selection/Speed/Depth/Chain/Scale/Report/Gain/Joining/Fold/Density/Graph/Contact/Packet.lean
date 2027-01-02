module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Position
import Mathlib.Tactic.Abel

/-! Read the marked complement on a family of actual matrices. The innermost wall in the next packet acts before the previous packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

variable [Fintype κ] (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J)

def remove (g : Sphere) : Module.End J (Space J) where
  toFun := erase b L G g
  map_add' := by
    intro x y
    simp only [Reconcile.Dynamic.erase,mul_add,map_add,Finset.sum_add_distrib,add_smul]
    abel
  map_smul' := by
    intro c x
    simp only [Reconcile.Dynamic.erase,mul_smul_comm,map_smul,smul_sub,Finset.smul_sum,RingHom.id_apply]
    refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
    rw [← Finset.smul_sum,smul_eq_mul,mul_smul]

def through (g : Sphere) : ℕ → Module.End J (Space J)
  | 0 => 1
  | n+1 => (remove b L G (sphere F.ratio g n)).comp (through g n)

theorem through_apply (g : Sphere) (n : ℕ) (x : Space J) :
    through F b L G g n x = packet b L G F.ratio g x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [through,LinearMap.comp_apply,ih,packet]; rfl

theorem peel (g : Sphere) (n k : ℕ) (x : Space J) :
    through F b L G (F.sink (n+1) g) (k+1) x =
      through F b L G (F.sink n g) k (erase b L G (F.sink (n+1) g) x) := by
  induction k with
  | zero =>
    have he (s : Sphere) : sphere F.ratio s 0 = s :=
      Prod.ext rfl (Subtype.ext ((congrArg (s.2.val * ·) (pow_zero F.ratio.val)).trans (mul_one _)))
    change Reconcile.Dynamic.erase b L G (sphere F.ratio (F.sink (n+1) g) 0) x =
      Reconcile.Dynamic.erase b L G (F.sink (n+1) g) x
    rw [he]
  | succ k ih =>
    rw [through,Joint.Density.Wall.advance,LinearMap.comp_apply,ih]
    rfl

def exterior (O : Space J →ₗ[J] J) (g : Sphere) (n : ℕ) : Space J →ₗ[J] J :=
  O.comp (through F b L G (F.sink n g) n)

def rear (g : Sphere) (i : κ) : Space J →ₗ[J] J :=
  L.comp (LinearMap.mul J _ (b.rear J g i))

theorem cut (O : Space J →ₗ[J] J) (g : Sphere) (n : ℕ) (x : Space J) :
    exterior F b L G O g n x =
      exterior F b L G O g (n+1) x +
      ∑ i, exterior F b L G O g n (b.front J (F.sink (n+1) g) i) *
        (G (F.sink (n+1) g) *ᵥ (fun k => rear b L (F.sink (n+1) g) k x)) i := by
  simp only [exterior,LinearMap.comp_apply,peel,Reconcile.Dynamic.erase,map_sub,map_sum,map_smul,smul_eq_mul]
  refine Eq.symm ?_
  rw [sub_add_eq_add_sub]
  apply sub_eq_of_eq_add
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  exact mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
