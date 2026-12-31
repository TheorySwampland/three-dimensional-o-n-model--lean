module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Measure contact on each face of the sphere in the common
chord metric and bound the number of parent cells uniformly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


def grid (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : Gas (Cell n) where
  clash x y := dist x.center y.center ≤ r
  self x := by simpa using hr
  symm := fun {x y} h => (dist_comm _ _).le.trans h

def contact (n : ℕ) (A : ℝ) (ha : 0 ≤ A) :=
  grid n (A/n) (div_nonneg ha (Nat.cast_nonneg n))

private theorem packing_step {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (i j : Cell (n*b)) (hij : dist j.center i.center ≤ (b:ℝ)*(A/((n*b:ℕ):ℝ))) :
    Cell.parent hb i ∈ Atlas.patch n j.center ((2+A)/n) := by
  refine mem_filter.mpr ⟨mem_univ _,(dist_triangle (Cell.parent hb i).center i.center j.center).trans ?_⟩
  rw [dist_comm (Cell.parent hb i).center i.center,dist_comm i.center j.center,add_div]
  refine add_le_add (Cell.parent_dist hb i) (hij.trans_eq ?_)
  rw [Nat.cast_mul]
  field_simp

private theorem canonical_image {I J : Type*} [inst : DecidableEq J]
    (f : I → J) (t : Finset I) :
    t.image f = @Finset.image I J (Classical.typeDecidableEq J) f t :=
  congrArg (fun d => @Finset.image I J d f t) (Subsingleton.elim inst _)

set_option maxHeartbeats 400000 in
theorem parent_count (ha : 0 ≤ A) :
    ∃ M : ℕ, ∀ n > 0, ∀ b : ℕ, ∀ hb : 0 < b, ∀ t : Finset (Cell (n*b)),
      (contact (n*b) A ha).Connected t →
        ((t.image (Cell.parent hb)).card:ℝ) ≤ M * (1 + (t.card:ℝ)/b) := by
  obtain ⟨M,hM⟩ := Atlas.packing (2+A)
  refine ⟨M,fun n hn b hb t ht => ?_⟩
  rw [canonical_image]
  exact Geometry.count (p := Cell.parent (n := n) hb) (M := M) ht (r := A / ((n*b:ℕ):ℝ))
    (z := @Cell.center (n*b)) (fun _ _ h => h) hb
    (fun i => Atlas.patch n i.center ((2+A)/n)) (fun i => hM n hn i.center)
    (packing_step hn hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
