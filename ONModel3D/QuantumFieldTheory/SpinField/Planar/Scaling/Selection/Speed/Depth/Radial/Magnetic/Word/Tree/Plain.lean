module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plain

/-! The full lattice tree gives exactly the ordinary lattice moment
when there are no marks, in the original order of the magnetic legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)

variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)

theorem roots_bare (h : Fits R T A B x) (he : IsEmpty (Chain s)) :
    roots A B x = univ := by
  refine eq_univ_of_forall fun i => Forest.mem_children.mpr ⟨mem_univ _,?_⟩
  intro j _ hj
  cases j with
  | inl j =>
    have hb := cover_radii h.outer h.finer x i
    exact hj.not_ge (add_nonneg (Real.sqrt_nonneg _) (hb.1.trans hb.2.le))
  | inr j => exact isEmptyElim j

theorem bare (he : IsEmpty (Chain s)) :
    value hν e F G h = ∫ σ, ∏ i : Leg s,
      (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val
        (StatisticalMechanics.shift (anchor T x (.inl i)) σ) ∂ν.toMeasure := by
  rw [value,expectation,roots_bare h he]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Fintype.prod_sum_type,prod_of_isEmpty (ι := Chain s),mul_one]
  exact prod_congr rfl fun i _ => congrFun (result_leg hν e F G h i) _

theorem plain {w : Flow.Family}
    (h : Fits R T A B (Flow.draw (Flow.kinds w) w.2)) (hp : Flow.Plain w) :
    value hν e F G h = Identify.lattice hν (spacing T) w := by
  let P := Flow.kinds w
  let u := Flow.single P
  have he : IsEmpty (Chain (Flow.form P)) := ⟨fun i => Flow.pick_chained P i (hp _)⟩
  have hu : univ.image (Flow.pick u) = univ := by
    have hs : univ.image (Flow.pick u) = u := u.image_orderEmbOfFin_univ rfl
    exact hs.trans (eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _,hp i⟩)
  erw [bare hν e F G h he,Identify.lattice,spinMoment,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  let f (j : Fin w.1) := (Equator.Rigid.axialUnit hν
    (Identify.leg_mesh (spacing T) (w.2 j).pin.2.1)).val *
      (σ (Collision.cell (spacing T) (w.2 j).center)).val (w.2 j).pin.2.2
  rw [← prod_mul_distrib]
  have hprod : (∏ i : Fin u.card, f (Flow.pick u i)) = ∏ j, f j := by
    rw [← prod_image (f := f) (Flow.pick u).injective.injOn,hu]
  refine Eq.trans ?_ hprod
  refine prod_congr rfl fun i _ => ?_
  rw [anchor,Lattice.origin,first,Flow.center_draw]
  simp only [leg,StatisticalMechanics.shift,add_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
