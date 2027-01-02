module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Entry

/-! The stem is evaluated at the next radius and the point at the present radius. The remaining amplitude is the actual open reading on the inner template. -/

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
    (G : Sphere → Matrix κ κ J) (O : Space J →ₗ[J] J)
    (u : Column J) (a : Color J) (g : Sphere) (c : Fin 2)

def weighted (n : ℕ) : Space J →ₗ[J] J :=
  factor F u.ratio g n • exterior F b L G O g n

def halo (n : ℕ) : J :=
  weighted F b L G O u g n (u.arm (F.sink n g) c)

def husk (n : ℕ) (d : Fin 2) : J :=
  weighted F b L G O u g n (u.point (F.sink n g) d)

def stem (n : ℕ) (i : κ) : J :=
  factor F u.ratio g (n+1) *
    exterior F b L G O g n (b.front J (F.sink (n+1) g) i)

def input (T : ℕ) (i : κ) : J :=
  rear b L g i (column F u a g c T)

def error (n T : ℕ) : J :=
  ∑ d, reference u a (F.sink (n+1) g) c d T *
    weighted F b L G O u g n (u.ratio (F.sink n g) • u.point (F.sink (n+1) g) d -
      u.point (F.sink n g) d)

theorem advance (n : ℕ) (x : Space J) :
    u.ratio (F.sink n g) * weighted F b L G O u g n x =
      weighted F b L G O u g (n+1) x +
        ∑ i, stem F b L G O u g n i *
          (G (F.sink (n+1) g) *ᵥ (fun k => rear b L (F.sink (n+1) g) k x)) i := by
  simp only [weighted,LinearMap.smul_apply,smul_eq_mul]
  rw [mul_left_comm,← mul_assoc,← show factor F u.ratio g (n+1) =
      factor F u.ratio g n * u.ratio (F.sink n g) from rfl,
    cut F b L G O g n x,mul_add,Finset.mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [stem,mul_assoc]

theorem input_read (he : F.ends = b.ends) (T : ℕ) (i : κ) :
    input F b L u a g c T i = ∑ k, F.ends.left i k •
      Flow.Mark.view L ((F.ends.outer k).at F.ends.unit g) (column F u a g c T) := by
  rw [input,rear,LinearMap.comp_apply,LinearMap.mul_apply',he,b.rear_eq,
    Finset.sum_mul,map_sum]
  exact sum_congr rfl fun k _ => by rw [smul_mul_assoc,map_smul,smul_eq_mul,Algebra.smul_def]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
