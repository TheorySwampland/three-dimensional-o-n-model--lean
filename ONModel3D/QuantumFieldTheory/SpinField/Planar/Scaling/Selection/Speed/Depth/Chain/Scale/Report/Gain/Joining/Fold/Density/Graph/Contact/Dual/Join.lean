module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Dual.Accumulate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Read
import Mathlib.Tactic.Abel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Shell

/-! Resolve the insertion alone by the finite telescoping identity on outer polynomials. The same ratio product enters the untouched part and every inner observation. -/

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
variable [Fintype κ] (u : Column J) (A : Sphere → Fin 2 → Space J →ₗ[J] J) (c : Fin 2)

local notation "S₁" => stem F b L G (against L X) u g
local notation "g₁" => F.sink
local notation "q₁" => factor F u.ratio g
local notation "X₁" => back F b L G g X

def observed (T : ℕ) (i : κ) :=
  (G g *ᵥ fun k => running F g u A c T (b.rear J g k)) i

def step (n T : ℕ) :=
  (q₁ n) * A (g₁ n g) c (X₁ n) +
    ∑ i, S₁ n i * observed F b G (g₁ (n+1) g) u A c T i

theorem split (n T : ℕ) :
    (q₁ n) * running F (g₁ n g) u A c (T+1) (X₁ n) =
      step F b L G g X u A c n T +
      (q₁ (n+1)) * running F (g₁ (n+1) g) u A c T (X₁ (n+1)) := by
  rw [running_step,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    sink_add,mul_add,← mul_assoc,← show q₁ (n+1) = q₁ n * u.ratio (g₁ n g) from rfl]
  let B := running F (g₁ (n+1) g) u A c T
  have h : (q₁ (n+1)) * B (X₁ (n+1)) =
      (q₁ (n+1)) * B (X₁ n) -
        ∑ i, S₁ n i * observed F b G (g₁ (n+1) g) u A c T i := by
    rw [back,reflect_read,mul_sub,mul_sum]
    refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
    rw [back_eq,stem,mul_assoc]
    rfl
  change _ = _ + q₁ (n+1) * B (X₁ (n+1))
  rw [step,h]
  unfold B
  abel

def retained (T n : ℕ) :=
  (q₁ n) * running F (g₁ n g) u A c (T-n) (X₁ n)

theorem inserted (T : ℕ) :
    running F g u A c T X =
      ∑ n ∈ range T, step F b L G g X u A c n (T-(n+1)) := by
  let f := retained F b L G g X u A c T
  have h₀ : f 0 = running F g u A c T X := by
    unfold f retained
    rw [sink_zero,factor,one_mul,back,Nat.sub_zero]
  have ht : f T = 0 := by
    unfold f retained
    rw [Nat.sub_self,running_zero,LinearMap.zero_apply,mul_zero]
  rw [← h₀,← sub_zero (f 0),← ht,← sum_range_sub' f]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  unfold f retained
  rw [show T-n = T-(n+1)+1 by omega,split,add_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual
end
end

/-! Splice the residual insertion into the same finite first cut as the point column. Both inner records occur at their own signed times. -/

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
variable [Fintype κ] (u : Column J) (a : Color J)
    (A : Sphere → Fin 2 → Space J →ₗ[J] J) (c : Fin 2)

local notation "R" => against L X
local notation "G₁" => G g
local notation "H₁" => husk F b L G R u g
local notation "S₁" => stem F b L G R u g
local notation "q₁" => factor F u.ratio g
local notation "X₁" => back F b L G g X

def response (T : ℕ) (i : κ) :=
  measured F L g u a A c T (b.rear J g i)

def transfer (T : ℕ) (i : κ) :=
  (G₁ *ᵥ response F b L g u a A c T) i

theorem transfer_split (T : ℕ) (i : κ) :
    transfer F b L G g u a A c T i =
      (G₁ *ᵥ input F b L u a g c T) i + observed F b G g u (residual L u A) c T i := by
  have hv : response F b L g u a A c T = input F b L u a g c T +
      (fun k => running F g u (residual L u A) c T (b.rear J g k)) := by
    funext k
    exact measured_split F L g (b.rear J g k) u a A c T
  rw [transfer,hv,Matrix.mulVec_add]
  rfl

def direct (n : ℕ) := q₁ n * A (F.sink n g) c (X₁ n)

def contribution (n T : ℕ) :=
  direct F b L G g X u A c n -
    (∑ d, H₁ n d * change F u a (F.sink n g) c d T) +
    ∑ i, S₁ n i * transfer F b L G (F.sink (n+1) g) u a A c (T-1) i

theorem direct_split (n : ℕ) :
    direct F b L G g X u A c n =
      halo F b L G R u g c n + q₁ n * residual L u A (F.sink n g) c (X₁ n) := by
  rw [direct,residual,LinearMap.sub_apply,against_comm L _ (X₁ n),back_eq,
    mul_sub,halo,weighted,LinearMap.smul_apply,smul_eq_mul]
  abel

theorem contribution_split (n T : ℕ) :
    contribution F b L G g X u a A c n T =
      shell F b L G R u a g c n T + step F b L G g X u (residual L u A) c n (T-1) := by
  rw [contribution,direct_split,step,shell]
  simp only [transfer_split,mul_add,sum_add_distrib]
  abel

theorem contributions (T : ℕ)
    (h : R (column F u a g c T) =
      ∑ n ∈ range T, shell F b L G R u a g c n (T-n)) :
    measured F L g u a A c T X =
      ∑ n ∈ range T, contribution F b L G g X u a A c n (T-n) := by
  rw [measured_split,h,inserted,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [contribution_split,Nat.sub_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Dual
end
