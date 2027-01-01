module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Registration

/-! At the final fixed scale a protected graph can register all
its own points. The two sides are then tested as a single graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Finset Network Network.Flow
open Spherical Spherical.Mixed
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Patch
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {g h : Spherical.Mixed.Graph} {s : ℝ}

structure Full (M : Spherical.Projection.Registration.Model F) (g : Spherical.Mixed.Graph) : Prop
    extends Patch.Cut.Packed M g where
  tuned : F.Tuned g.word
  small_center : ∀ i, (g.word.2 i).marks ≠ 0 →
    QFTInfra.Foundation.radius (g.word.2 i).center ≤ 2

theorem Full.valid (hg : Full M g) (hs : M.radius*s = 1) :
    M.Valid g.point s univ g := by
  refine ⟨hg.tuned,hg.safety,hg.internal,hg.small_center,fun i => ⟨i,mem_univ i,?_⟩⟩
  rw [dist_self,zero_add,hs]
  exact hg.small i

theorem Full.union (hg : Full M g) (hh : Full M h) (ha : Patch.Separated M g h) :
    Full M (Patch.union g h) := by
  have hp (i) : Full M (Patch.pair g h i) := by cases i; exact hg; exact hh
  refine ⟨hg.toPacked.union hh.toPacked ha,?_,?_⟩ <;> intro i <;>
    obtain ⟨⟨j,i⟩,rfl⟩ := (position (Patch.pair g h)).surjective i
  · unfold Patch.union
    rw [pool_item]
    exact (hp j).tuned i
  simp only [Patch.union,pool_item]
  exact (hp j).small_center i

theorem Full.bound {T : ℝ} {f : Spherical.Mixed.Graph → ℝ}
    (hg : Full M g) (hh : Full M h) (ha : Patch.Separated M g h)
    (hs : M.radius*s = 1) (ht : 0 ≤ T)
    (he : ∀ a : Spherical.Mixed.Graph, M.Valid a.point s univ a → |f a| ≤ T*M.price s a) :
    |f (Patch.union g h)| ≤ T*(M.price s g*M.price s h) :=
  (he _ ((hg.union hh ha).valid hs)).trans
    (mul_le_mul_of_nonneg_left (Patch.union_cost M s g h) ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
