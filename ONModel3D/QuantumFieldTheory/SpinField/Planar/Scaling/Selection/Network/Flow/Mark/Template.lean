module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Row

/-! The entry of a matrix of marked pairings is the finite weighted sum over the original pair of endpoint patterns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open scoped Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]

variable (F : Frame κ) (L : Space J →ₗ[J] J)

omit [Fintype κ] in
theorem row_apply (i : κ) (x : Space J) :
    row F L i x = ∑ j, algebraMap ℝ J (F.ends.left i j) *
      view L (F.topWord j Frame.unit.2) x := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

omit [Fintype κ] in
theorem column_apply (V : Space J →ₗ[J] J) (i : κ) :
    V (column F J i) = ∑ j, algebraMap ℝ J (F.ends.right i j) * V (word J (F.lowWord j)) := by
  simp only [column,map_sum,map_smul,smul_eq_mul]

omit [Fintype κ] in
theorem matrix_entry (A : Module.End J (Space J)) (i j : κ) :
    row F L i (A (column F J j)) =
      ∑ q : Fin F.ends.count × Fin F.ends.count,
        algebraMap ℝ J (F.ends.left i q.1 * F.ends.right j q.2) *
          view L (F.topWord q.1 Frame.unit.2) (A (word J (F.lowWord q.2))) := by
  rw [row_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  change _ * ((view L (F.topWord u Frame.unit.2)).comp A) (column F J j) = _
  rw [column_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul,mul_assoc]
  rfl

/-- Positive levels insert one mark between each two radial steps. -/
def Chain.level {X : Type} [AddCommGroup X] [Module J X] (a : Chain κ J X) :
    ℕ → Module.End J X
  | 0 => 1
  | n+1 => a.marked n

def Bridge (a : Chain κ J (Space J)) (R : Family → J) : Prop :=
  ∀ i j n, R (F.bridge i j n) = view L (F.topWord i Frame.unit.2)
    (a.level n (word J (F.lowWord j)))

theorem Bridge.entry {D : Module.End J (κ → J)} {hd : ∀ y, gram F L (D y) = y}
    {R : Family → J} (hb : Bridge F L (panel F L D hd) R) (i j : κ) (n : ℕ) :
    let a := panel F L D hd
    a.G (a.level n (a.F (Pi.single j 1))) i =
      ∑ q : Fin F.ends.count × Fin F.ends.count,
        algebraMap ℝ J (F.ends.left i q.1 * F.ends.right j q.2) * R (F.bridge q.1 q.2 n) := by
  intro a
  change row F L i (a.level n (fill (column F J) (Pi.single j 1))) = _
  rw [fill_single,matrix_entry]
  exact Finset.sum_congr rfl fun q _ => congrArg (_ * ·) (hb q.1 q.2 n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
