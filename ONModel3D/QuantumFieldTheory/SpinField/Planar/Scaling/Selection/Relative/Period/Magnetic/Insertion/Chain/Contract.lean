module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Columns
import Mathlib.Tactic.Abel

/-! Contract the two endpoint weight tables with an arbitrary matrix before reading either side of the cut. -/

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

local notation "I" => Fin F.ends.count
local notation "P" => Fin F.ends.count × Fin F.ends.count
local notation "u" => algebraMap ℝ J

def clamp (A : κ → κ → J) (q : P) :=
  ∑ j, (∑ i, A i j * u (F.ends.right i q.2)) * u (F.ends.left j q.1)

theorem contract (A : κ → κ → J) (a c : I → J) :
    (∑ i, ∑ j, A i j * ((∑ l, u (F.ends.left j l) * a l) *
      (∑ k, u (F.ends.right i k) * c k))) =
    ∑ q : P, clamp F A q * a q.1 * c q.2 := by
  rw [Fintype.sum_prod_type]
  simp only [clamp,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j, ∑ l, ∑ k, ∑ i, A i j * ((u (F.ends.left j l) * a l) *
          (u (F.ends.right i k) * c k)) := by
      refine sum_congr rfl fun j _ => ?_
      conv_lhs => enter [2,i]; rw [sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_comm
    _ = _ := by
      conv_rhs => enter [2,l]; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
      ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
