module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Packet
import Mathlib.Tactic.Abel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Column

/-! Move one finite projection from the inner observable to the outer polynomial. This permits a measured insertion to be integrated as a linear functional of the untouched letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)
    (b : Book κ) (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    (g : Sphere) (X : Space J)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
def against (X : Space J) : Space J →ₗ[J] J :=
  L.comp (LinearMap.mul J _ X)

omit [Algebra ℝ J] in
theorem against_apply (Y : Space J) : against L X Y = L (X * Y) := rfl

omit [Algebra ℝ J] in
theorem against_comm (Y : Space J) : against L X Y = against L Y X :=
  congrArg L (mul_comm X Y)

variable [Fintype κ]

def reflect (g : Sphere) (X : Space J) :=
  X - ∑ i, against L X (b.front J g i) • ∑ j, G g i j • b.rear J g j

theorem reflect_read (U : Space J →ₗ[J] J) :
    U (reflect b L G g X) =
      U X - ∑ i, against L X (b.front J g i) *
        (G g *ᵥ (fun j => U (b.rear J g j))) i := by
  simp only [reflect,map_sub,map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct]

theorem reflect_apply (Y : Space J) :
    against L (reflect b L G g X) Y = against L X (erase b L G g Y) := by
  rw [against_comm,reflect_read]
  rw [against_comm L Y X]
  simp only [Reconcile.Dynamic.erase,map_sub,map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  rw [mul_comm]
  exact congrArg (· * _) (sum_congr rfl fun j _ => congrArg (G g i j * ·)
    (against_comm L Y (b.rear J g j)))

def back (g : Sphere) (X : Space J) : ℕ → Space J
  | 0 => X
  | n+1 => reflect b L G (F.sink (n+1) g) (back g X n)

theorem back_apply (n : ℕ) (Y : Space J) :
    against L (back F b L G g X n) Y = exterior F b L G (against L X) g n Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    rw [back,reflect_apply,ih,exterior,exterior,LinearMap.comp_apply,LinearMap.comp_apply,peel]

theorem back_eq (n : ℕ) :
    against L (back F b L G g X n) = exterior F b L G (against L X) g n :=
  LinearMap.ext (back_apply F b L G g X n)

theorem correction (n : ℕ) :
    back F b L G g X n - X = -∑ j ∈ range n, ∑ i,
      exterior F b L G (against L X) g j (b.front J (F.sink (j+1) g) i) •
        ∑ k, G (F.sink (j+1) g) i k • b.rear J (F.sink (j+1) g) k := by
  induction n with
  | zero => simp [back]
  | succ n ih =>
    rw [back,reflect,sum_range_succ,back_eq]
    rw [sub_right_comm,ih]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual
end
end

/-! The annular insertion is a linear functional on the outer letters, with a separate reference read for each orientation. It need not have a polynomial representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)
    (b : Book κ) (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    (g : Sphere) (X : Space J)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable (u : Column J) (a : Color J)
    (A : Sphere → Fin 2 → Space J →ₗ[J] J) (c : Fin 2)

def running (T : ℕ) : Space J →ₗ[J] J :=
  ∑ j ∈ range T, factor F u.ratio g j • A (F.sink j g) c

def measured (T : ℕ) : Space J →ₗ[J] J :=
  running F g u A c T - ∑ d, reference u a g c d T • against L (u.point g d)

def residual (g : Sphere) (d : Fin 2) : Space J →ₗ[J] J :=
  A g d - against L (u.arm g d)

omit [Algebra ℝ J] in
theorem running_zero : running F g u A c 0 = 0 := by simp [running]

omit [Algebra ℝ J] in
theorem running_step (T : ℕ) :
    running F g u A c (T+1) =
      A g c + u.ratio g • running F (F.sink 1 g) u A c T := by
  rw [running,sum_range_succ',running,Finset.smul_sum,add_comm]
  simp only [factor_first,sink_add,Nat.add_comm 1,mul_smul,
    show factor F u.ratio g 0 = 1 from rfl,one_smul,sink_zero]

theorem measured_read (T : ℕ) :
    measured F L g u a A c T X = (∑ j ∈ range T,
        (factor F u.ratio g j * A (F.sink j g) c X)) -
      ∑ d, reference u a g c d T * against L X (u.point g d) := by
  simp only [measured,running,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine congrArg (_ - ·) (sum_congr rfl fun d _ => ?_)
  rw [against_comm L _ X]

theorem measured_split (T : ℕ) :
    measured F L g u a A c T X = against L X (column F u a g c T) +
      running F g u (residual L u A) c T X := by
  rw [measured_read,column]
  simp only [running,residual,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    map_sub,map_sum,map_smul,smul_eq_mul,mul_sub,sum_sub_distrib]
  have he (j : ℕ) := against_comm L (u.arm (F.sink j g) c) X
  simp only [he]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual
end
