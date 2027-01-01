module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Actual

/-! The unmarked program is precisely the magnetic word on the
common chart. This holds before registration, including repeated
centers, because branch indices are retained until the final read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Speed.Depth.Radial.Magnetic.Word

namespace Graph

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (g : Graph) (w : Atlas.Space) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) {F : Frame κ}

theorem preserves (hp : Plain g.word) : Plain (g.place w) :=
  fun i => (marks (g.pole i) w (g.word.2 i)).trans (hp i)

private theorem all_legs {x : Family} (hp : Plain x) :
    IsEmpty (Diagram.Chain (form (kinds x))) :=
  ⟨fun i => pick_chained (kinds x) i (hp _)⟩

private theorem points_at {x : Family} (hp : Plain x) :
    Function.Bijective (pick (Network.Flow.single (kinds x))) := by
  have he : Network.Flow.single (kinds x) = univ :=
    filter_true_of_mem fun i _ => hp i
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨(pick _).injective,by rw [Fintype.card_fin,he,card_univ,Fintype.card_fin]⟩

omit [Fintype κ] in
private theorem roots {x : Family} (h : Fit F) (hp : Plain x) :
    Diagram.Forest.roots F.protect F.ratio.val (Tree.data x) univ = univ := by
  have := all_legs hp
  refine Finset.filter_true_of_mem ?_
  intro i _ j _ hij
  cases j with
  | inr j => exact isEmptyElim j
  | inl j =>
    have ha := one_lt_two.trans_le (Book.bound h)
    have ho := (Diagram.cover_radii ha h.ratio (Tree.data x) i).1.trans
      (Diagram.cover_radii ha h.ratio (Tree.data x) i).2.le
    exact (add_nonneg (Real.sqrt_nonneg _) ho).not_gt hij

theorem plain (h : Fit F) (hp : Plain (g.place w)) :
    g.value w b L D F = L (Mark.word J (g.place w)) := by
  let x := g.place w
  have := all_legs hp
  have ha := one_lt_two.trans_le (Book.bound h)
  unfold value state Book.code
  rw [Cut.Scheme.program,Source.merge,roots h hp,Fintype.prod_sum_type]
  simp only [Fintype.prod_empty,mul_one]
  refine congrArg L (Eq.trans ?_ (Fintype.prod_equiv (Equiv.ofBijective _ (points_at hp))
    (fun i => token J ((Tree.data x).1 i)) (fun i => token J (x.2 i).pin) (fun _ => rfl)))
  refine prod_congr rfl fun i _ => ?_
  rw [congrFun ((b.scheme _).branch_eq ha h.ratio (Tree.data x)) (.inl i),
    Cut.Scheme.step,Source.word,Multiset.map_singleton,Multiset.prod_singleton]
  rfl

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
