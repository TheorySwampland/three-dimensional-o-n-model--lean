module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the protection of the actual drawing to place all children in their parent's small ball, with enough room for both their image prices and their replacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

open Mobius.Table (unit)
open Diagram.Forest (subtree children roots length)
open Mobius.Table (kids_eq kids_inside kids_apart extent_pos extent_le)
variable {C L : ℝ} {b : ℕ} {j : Branch s}

theorem margin (hA : 4096 ≤ A) (hB : A^2 < B) (hx : Valid A B x)
    {o : Option (Branch s)} {i j : Branch s} (hi : i ∈ kids B x o) (hj : j ∈ kids B x o)
    (hij : i ≠ j) :
    200*(extent B x i + extent B x j) <
      QFTInfra.Foundation.radius (Diagram.center x (Diagram.first i) - Diagram.center x (Diagram.first j)) := by
  have h₁ : 1 < A := by linarith only [hA]
  have hp : 0 < B := (sq_nonneg _).trans_lt hB
  rw [kids_eq h₁ hB hx] at hi hj
  have h := Diagram.Forest.sibling_margin hx h₁ hB hi hj hij (u := 200) (v := 200)
    (by linarith only [hA]) (by linarith only [hA])
  linarith only [h,extent_le hp x i,extent_le hp x j]

theorem chamber (hA : 4096 ≤ A) (hB : A^2 < B) (hx : Valid A B x)
    {i : Chain s} {j : Branch s} (hj : j ∈ kids B x (some (.inr i))) :
    QFTInfra.Foundation.radius (Diagram.center x (Diagram.first j) - (x.2 i).1) ≤ (x.2 i).2.val*unit/4 ∧
      64 * extent B x j ≤ (x.2 i).2.val*unit := by
  have h₁ : 1 < A := by linarith only [hA]
  have hp : 0 < B := (sq_nonneg _).trans_lt hB
  have ha : 0 < A := zero_lt_one.trans h₁
  have hr : 0 < (x.2 i).2.val := (x.2 i).2.property
  have hfirst : Diagram.size B x (Diagram.first (.inr i)) = (x.2 i).2.val := by
    change (x.2 i).2.val * B^0 = _
    rw [pow_zero,mul_one]
  rw [kids_eq h₁ hB hx] at hj
  have h := Diagram.Forest.child_margin h₁ hB hj
  rw [hfirst,Mobius.radius_comm] at h
  change QFTInfra.Foundation.radius (Diagram.center x (Diagram.first j) - (x.2 i).1) +
    A * Diagram.size B x (Diagram.last j) < (x.2 i).2.val/A at h
  have hv : (x.2 i).2.val/A ≤ (x.2 i).2.val*unit/4 := by
    rw [div_le_iff₀ ha]
    unfold unit
    linarith only [mul_le_mul_of_nonneg_left hA hr.le]
  have hs := Diagram.positive hp x (last j)
  have ht := h.trans_le hv
  refine ⟨(le_add_of_nonneg_right (mul_nonneg ha.le hs.le)).trans ht.le,?_⟩
  have hz := Mobius.radius_nonneg (Diagram.center x (Diagram.first j) - (x.2 i).1)
  linarith only [ht,hz,hs,mul_le_mul_of_nonneg_right hA hs.le,extent_le hp x j]

theorem clean_prod {ι : Type} (J : Finset ι) {U : ι → Set (Point 2)} {F : ι → Table}
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (U i) (U j))
    (h : ∀ i ∈ J, F i ∈ Clean (U i)) : (∏ i ∈ J, F i) ∈ Clean (⋃ i ∈ J, U i) := by
  induction J using Finset.induction_on with
  | empty => rw [prod_empty]; exact Table.clean_one
  | @insert i J hi ih =>
    rw [prod_insert hi,Finset.set_biUnion_insert]
    refine Table.clean_mul (h i (mem_insert_self ..)) (ih
      (fun j hj l hl => hd j (mem_insert_of_mem hj) l (mem_insert_of_mem hl))
      (fun j hj => h j (mem_insert_of_mem hj))) ?_
    exact Set.disjoint_iUnion₂_right.mpr fun j hj =>
      hd i (mem_insert_self ..) j (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
