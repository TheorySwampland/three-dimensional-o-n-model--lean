module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Remote

/-! Use the true empty exterior, keeping its masked readings until vacuum subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open scoped Matrix Classical

namespace Annulus

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {I : Family → Point 2 → J}
    {g : Sphere}

private theorem reindex {n k : ℕ} (h : n = k) (a : Fin n → Item) (b : Fin k → Item)
    (he : ∀ i, a (i.cast h.symm) = b i) : (⟨n,a⟩ : Family) = ⟨k,b⟩ := by
  subst k
  exact congrArg (Sigma.mk n) (funext he)

theorem vacant_join (w : Family) : join vacant w = w := by
  refine reindex (Nat.zero_add w.1) (Fin.append vacant.2 w.2) w.2 fun i => ?_
  have hi : Fin.cast (Nat.zero_add w.1).symm i = Fin.natAdd 0 i :=
    Fin.ext (Nat.zero_add _).symm
  rw [hi]
  exact Fin.append_right _ _ _

theorem vacant_proper (F : Frame κ) : Room.Proper F vacant :=
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem vacant_enclosure (hg : ∃ n : ℤ, g.2.val = F.period^n) : Room.Enclosure F vacant g :=
  ⟨vacant_proper F,hg,fun i => Fin.elim0 i⟩

theorem vacant_plain : Plain vacant := fun i => Fin.elim0 i

theorem empty_far (hi : I vacant = 0) (F : Frame κ) (N : Tuning κ) (g : Sphere) :
    Sums (far F N I (vacant,g)) 0 := by
  have he (n) : far F N I (vacant,g) n = 0 := by
    apply Total.eq
    intro μ
    simp [hi]
  intro μ
  simp only [he,map_zero]
  exact hasSum_zero

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
