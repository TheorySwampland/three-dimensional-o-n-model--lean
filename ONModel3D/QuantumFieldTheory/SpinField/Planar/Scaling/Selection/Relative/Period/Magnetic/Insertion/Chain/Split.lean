module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Capped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Telescope
import Mathlib.Tactic.Abel

/-! At a contact all omitted contributions are ordinary stem values times the moved readings of the core. At a distant insertion the new reading is applied only after the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere
local notation "G" => packet t F.ratio y
local notation "Z" => b.packet L D F.ratio

open Insertion.Tree.Route (physical erase_eq)
open Joint.Density.Wall (observe)
variable (D₁ : Matrix κ κ J) (O : Space J →ₗ[J] J) (x : Space J) (n : ℕ)
local notation "T" => physical b L H D D₁
local notation "X" => (Branch.leaf x : Branch E Sphere)

theorem close_sum (hh : ∀ j < n, hit y (sphere F.ratio (F.sink n g) j) = true) :
    O (packet T F.ratio y (F.sink n g) X n).closed +
      ∑ j ∈ range n, ∑ i,
        O (Z (F.sink j g) (b.front J (F.sink (j+1) g) i) j) *
          D (fun k => H (b.rear J (F.sink (j+1) g) k * x)) i = 0 := by
  induction n with
  | zero => simp [packet,Branch.leaf]
  | succ n ih =>
    have hc := congrArg O (closed_sub F b L H D y g D₁ x hh)
    rw [map_sub,map_neg,map_sum] at hc
    simp only [map_smul,smul_eq_mul,observe] at hc
    have he (i : κ) := mul_comm (D (fun k => H (b.rear J (F.sink (n+1) g) k * x)) i)
      (O (Z (F.sink n g) (b.front J (F.sink (n+1) g) i) n))
    simp only [he] at hc
    rw [Finset.sum_range_succ,sub_eq_iff_eq_add.mp hc]
    rw [← ih (rest_hit F y g hh)]
    abel

theorem close (v : E) (hh : ∀ j < n, hit y (sphere F.ratio (F.sink n g) j) = true) :
    H (v*x) = (Template.read L H).root (Branch.leaf v *
      packet T F.ratio y (F.sink n g) X n) +
      ∑ j ∈ range n, ∑ i,
        L (v * Z (F.sink j g) (b.front J (F.sink (j+1) g) i) j) *
          D (fun k => H (b.rear J (F.sink (j+1) g) k * x)) i := by
  let K := L.comp (LinearMap.mul J _ v)
  let z := packet T F.ratio y (F.sink n g) X n
  have hc := close_sum F b L H D y g D₁ K x n hh
  have hk : z.openPart = x := (kept F T y _ n hh X).trans (sub_zero _)
  rw [mul_comm (Branch.leaf v),Insertion.Tree.Reading.root_mul _ _ (Branch.leaf_outside v)]
  change H (v*x) = H (z.openPart * v) + L (z.closed * v) + _
  rw [mul_comm z.closed]
  unfold K at hc
  simp only [LinearMap.comp_apply,LinearMap.mul_apply'] at hc
  rw [hk,mul_comm x,add_assoc,hc,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
