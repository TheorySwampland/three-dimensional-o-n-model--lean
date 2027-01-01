module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Resize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Matrix

/-! The measured exterior point column at any admissible radius is the same unit column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Print (Character)
open scoped Classical

namespace Wall

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {O : Family} {g : Sphere} {L : Space J →ₗ[J] J}
    {χ : ℝ → J} (hf : Fit F) (hs : Similar L)
    (hχ : Character χ) (hu : ∀ τ : Spacing, Center L τ (χ τ.val⁻¹))
    [Fintype κ] {b : Book κ} {N : Tuning κ}
    (he : F.ends = b.ends) (p : Slot.Placement F (1/3))

def pointColumn (F : Frame κ) (L : Space J →ₗ[J] J) (e : J) (c : Fin 2) (i : κ) : J :=
  e * Mark.top F L (phi J c) i

theorem affine_leaf (J : Type) [CommRing J] (g : Sphere) (c : Fin 2) :
    affine J g (phi J c) = word J (leaf (g,c)) := by
  rw [phi,word_leaf,word_leaf,affine_token]
  refine congrArg (token J) (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl))
  · change g.1 + g.2.val • (0 : Point 2) = _
    rw [smul_zero,add_zero]
  exact mul_one g.2.val

include hf hs hχ hu he p in
theorem rear_leg (N : Tuning κ) (g : Sphere) (hg : ∃ k : ℤ, g.2.val = F.period^k)
    (i : κ) (c : Fin 2) (n j : ℕ) :
    χ F.ratio.val^n * L (b.rear J (F.sink j g) i *
      word J (Room.leafAt F N (F.sink n g) c)) =
      χ F.ratio.val^j * pointColumn F L (χ (F.finer N.soft).val) c i := by
  have hh : L (b.rear J (F.sink j g) i * word J (leaf (F.sink j g,c))) =
      Mark.top F L (phi J c) i := by
    rw [← affine_leaf,← b.affine_rear,← map_mul,hs,Book.rear_unit L he]
    rfl
  rw [pointColumn,← hh,← mul_assoc,rear he]
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm (χ F.ratio.val^n) (algebraMap ℝ J _),
    mul_left_comm (_ * _) (algebraMap ℝ J _)]
  refine congrArg (_ * ·) ?_
  let O := (F.ends.outer k).at F.ends.unit (F.sink j g)
  have hc : Room.ClearAt F O (F.sink j g) := Room.clear_outer hf p (Room.power_bottom hg j) k
  have hp : Plain O := Pattern.plain _ _ _
  rw [mul_assoc]
  exact (match_leg hf hs hχ hu N hc hp c n).trans (congrArg (χ F.ratio.val^j * ·)
    (by
      have hz := reset_leg hf hs hχ hu N hc hp c 0
      rw [pow_zero,one_mul] at hz
      have ht (s : Sphere) : F.sink 0 s = s :=
        Prod.ext rfl (Subtype.ext ((Room.bottom_val _ _ _).trans (by rw [pow_zero,inv_one,one_mul])))
      rw [ht] at hz
      rw [Annulus.plain,moment,word_join] at hz
      exact hz))

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
