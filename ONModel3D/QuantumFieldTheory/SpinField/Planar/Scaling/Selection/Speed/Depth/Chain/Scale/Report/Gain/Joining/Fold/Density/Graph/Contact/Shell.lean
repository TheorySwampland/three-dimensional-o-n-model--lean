module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Read
import Mathlib.Tactic.Abel

/-! One shell contributes its own arm, the change of the two reference amplitudes, and one transfer through the actual matrix. The change of units remains explicit. -/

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

local notation "R" => weighted F b L G O u g
local notation "S" => stem F b L G O u g
local notation "X" => halo F b L G O u g c
local notation "H" => husk F b L G O u g
local notation "E" => error F b L G O u a g c

def shell (n T : ℕ) : J :=
  X n - ∑ d, H n d * change F u a (F.sink n g) c d T +
    ∑ i, S n i * (G (F.sink (n+1) g) *ᵥ
      input F b L u a (F.sink (n+1) g) c (T-1)) i

theorem first (n T : ℕ) :
    R n (column F u a (F.sink n g) c (T+1)) =
      shell F b L G O u a g c n (T+1) + E n T +
        R (n+1) (column F u a (F.sink (n+1) g) c T) := by
  rw [column_step F u a _ _ T,sink_add,map_add,map_add,map_sub,map_smul,smul_eq_mul,
    advance F b L G O u g]
  have hm :
      R n (∑ d, change F u a (F.sink n g) c d (T+1) • u.point (F.sink n g) d) =
      ∑ d, H n d * change F u a (F.sink n g) c d (T+1) := by
    rw [map_sum]
    exact sum_congr rfl fun d _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  rw [hm,shell,Nat.add_sub_cancel]
  rw [show input F b L u a (F.sink (n+1) g) c T =
    fun k => rear b L (F.sink (n+1) g) k (column F u a (F.sink (n+1) g) c T) from rfl]
  simp only [error,map_sum,map_smul,smul_eq_mul,halo]
  abel

def remaining (T n : ℕ) : J :=
  R n (column F u a (F.sink n g) c (T-n))

theorem decompose (T : ℕ) :
    O (column F u a g c T) =
      ∑ n ∈ range T, (shell F b L G O u a g c n (T-n) + E n (T-(n+1))) := by
  let f := remaining F b L G O u a g c T
  have hf : f 0 = O (column F u a g c T) := by
    unfold f remaining weighted
    rw [sink_zero, Nat.sub_zero,factor,one_smul]
    rfl
  have ht : f T = 0 := by
    unfold f remaining
    rw [Nat.sub_self,column_zero,map_zero]
  rw [← hf,← sub_zero (f 0),← ht,← sum_range_sub' f]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  have hd : T-n = T-(n+1)+1 := by omega
  unfold f remaining
  rw [hd,first,add_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
