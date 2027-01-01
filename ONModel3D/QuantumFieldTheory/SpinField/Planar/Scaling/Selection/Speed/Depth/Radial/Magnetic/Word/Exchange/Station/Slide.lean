module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Bound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Transport the two-site tests before reading any rings. A child with a fixed rounding offset moves by exactly the same vector as its parent reference block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis)
open Expense (StateSpace Position pointKernel)
open Entry (sample Output)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m j d k n n' : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {Q : Model (StateSpace A m j)}
    {mark : Fin 2 → A → ℝ} {r s M B E Z : ℝ} {a b : Direction}
    {p u : Site}
local notation "S" => box (extentBox m j)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {i₀ : ℕ} {t : ℤ} {x : X}
    {η : ℝ} {i : Fin 2}
open Lift (Move)
local notation "D" => exp (Layout.budget m 1*(j:ℝ))
variable [Nonempty A]

def cost (B η M : ℝ) := (B*B*η)*(M*M)

omit [Nonempty A] in
theorem loc_move (z v : Point K j d) (h : z.parent = 0) (o : Offset m) :
    v.loc o = width m • v.parent + z.loc o := by
  rw [Point.loc,Point.loc,h,smul_zero,zero_add]

omit [Nonempty A] in
theorem loc_offset (z : Point K j d) (o : Offset m) :
    z.loc o = o.val + z.loc (origin m) := by
  rw [Point.loc,Point.loc_origin,add_comm]

theorem parents (hb : Baseline U i₀ t) (hc' : Consistent U i₀ t)
    (hm : Move U i₀ t x S k D η) (z g v w : Point K j d)
    (hz : z.parent = 0) (hw : w.parent = v.parent + g.parent)
    (hB : 0 < B) (hf : ∀ y, |mark i y| ≤ B) (ht : testNorm k r b ≤ M)
    (hη : 0 ≤ η) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let q := table hb S x
    testNorm k r (q.law (v.raised mark b i*w.raised mark b i) -
      q.law (z.raised mark b i*g.raised mark b i)) ≤ cost B η M := by
  intro q
  rw [← neg_sub,map_neg_eq_map]
  exact Lift.shifted hb hc' hm v.parent_bound
    (Lift.parent_follows z.letter.within v.letter.within (by rw [hz,add_zero]) (mark i))
    (Lift.parent_follows g.letter.within w.letter.within hw (mark i))
    hB (fun y => hf (y ⟨_,mem_singleton_self _⟩)) (fun y => hf (y ⟨_,mem_singleton_self _⟩)) ht ht hη hr hr'

theorem mixed (hb : Baseline U i₀ t) (hc' : Consistent U i₀ t)
    (hm : Move U i₀ t x S k D η) (z g v w : Point K j d)
    (hz : z.parent = 0) (hw : w.parent = v.parent + g.parent)
    (hB : 0 < B) (hf : ∀ y, |mark i y| ≤ B)
    (ha : testNorm k r a ≤ M) (ht : testNorm k r b ≤ M)
    (hη : 0 ≤ η) (hr : 0 ≤ r) (hr' : r ≤ 1) (o : Offset m) :
    let q := table hb S x
    testNorm k r (q.law (v.field mark a i o*w.raised mark b i) -
      q.law (z.field mark a i o*g.raised mark b i)) ≤ cost B η M := by
  intro q
  rw [← neg_sub,map_neg_eq_map]
  exact Lift.shifted hb hc' hm v.parent_bound
    (Lift.point_follows (z.child o).property (v.child o).property (loc_move z v hz o) (mark i))
    (Lift.parent_follows g.letter.within w.letter.within hw (mark i))
    hB hf (fun y => hf (y ⟨_,mem_singleton_self _⟩)) ha ht hη hr hr'

theorem children (hb : Baseline U i₀ t) (hc' : Consistent U i₀ t)
    (hm : Move U i₀ t x S k D η) (z g : Point K j d)
    (hz : z.parent = 0) (hB : 0 < B) (hf : ∀ y, |mark i y| ≤ B)
    (ha : testNorm k r a ≤ M)
    (hη : 0 ≤ η) (hr : 0 ≤ r) (hr' : r ≤ 1) (o : Offset m) :
    let q := table hb S x
    testNorm k r (q.law (z.field mark a i o*g.field mark a i o) -
      q.law (z.field mark a i (origin m)*g.field mark a i (origin m))) ≤ cost B η M := by
  intro q
  have hu : ‖o.val‖ ≤ D := by simpa only [Point.loc,hz,smul_zero,zero_add] using z.shift o
  rw [← neg_sub,map_neg_eq_map]
  exact Lift.shifted hb hc' hm hu
    (Lift.point_follows (z.child (origin m)).property (z.child o).property (loc_offset z o) (mark i))
    (Lift.point_follows (g.child (origin m)).property (g.child o).property (loc_offset g o) (mark i))
    hB hf hf ha ha hη hr hr'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station
end
