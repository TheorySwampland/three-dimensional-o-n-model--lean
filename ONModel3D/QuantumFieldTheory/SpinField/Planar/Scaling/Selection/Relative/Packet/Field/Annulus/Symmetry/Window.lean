module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Word

/-! Rotate the separated test windows in their punctured
ball. Signed permutation of the components commutes with radial
inversion and with the placement of the reflected windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Recovery.Letter.Restart.Symmetry (point point_linear point_linear_apply matrix matrix_point)
open Stress.Multiple.Expansion.Window
open Meet.Restart.Tagged

def test (u : Axis) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (point_linear u).symm.toContinuousLinearEquiv

theorem test_apply (u : Axis) (f : RealTest) (x : Point 2) :
    test u f (point u x) = f x := by
  change f ((point_linear u).symm (point_linear u x)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem support (u : Axis) (f : RealTest) :
    tsupport ⇑(test u f) ⊆ (point_linear u).symm ⁻¹' tsupport ⇑f :=
  closure_minimal (fun _ hx => subset_tsupport _ hx)
    ((isClosed_tsupport _).preimage (point_linear u).symm.continuous)

theorem valid (u : Axis) {n : ℕ} {f : Fin n → RealTest} (hf : Valid f) :
    Valid (test u ∘ f) := by
  refine ⟨fun i => (hf.compact i).comp_homeomorph (point_linear u).symm.toHomeomorph,
    fun i y hy => ?_,fun i j hij => ?_⟩
  · obtain ⟨hn,hr⟩ := hf.inside i _ (support u _ hy)
    have he : point u ((point_linear u).symm y) = y :=
      (point_linear u).apply_symm_apply y
    refine ⟨fun hz => hn (by rw [hz,map_zero]),?_⟩
    have h := radius_point u ((point_linear u).symm y)
    rw [he] at h
    exact h.trans_lt hr
  exact Set.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (hf.disjoint hij) (support u _ hi) (support u _ hj)

def rotated (g : Group3) (w : Word) : Word :=
  ⟨w.n,g.2.perm ∘ w.l,test g.1 ∘ w.f,valid g.1 w.valid⟩

theorem inverse_point (u : Axis) (x : Point 2) :
    UniqueCFT.Kelvin.inv (point u x) = point u (UniqueCFT.Kelvin.inv x) := by
  rw [← matrix_point,← matrix_point]
  exact Stress.Insertion.Radial.inv_spatial
    (Recovery.Letter.Restart.Symmetry.matrix_orthogonal u) x

theorem test_kelvin (Δ : ℝ) (g : Group3) (w : Word) (i : Fin w.n) (x : Point 2) :
    kelvin Δ ((rotated g w).f i) (point g.1 x) = kelvin Δ (w.f i) x := by
  erw [kelvin_acts Δ _ ((rotated g w).good i),kelvin_acts Δ _ (w.good i),
    radius_point,inverse_point]
  exact congrArg (_ * ·) (test_apply g.1 _ _)

theorem test_reflected (Δ : ℝ) (r : Spacing) (g : Group3) (w : Word)
    (i : Fin w.n) (x : Point 2) :
    placeTest Δ r 0 (kelvin Δ ((rotated g w).f i)) (point g.1 x) =
      placeTest Δ r 0 (kelvin Δ (w.f i)) x := by
  obtain ⟨z,hz⟩ := (Dilation.space r).surjective x
  change r.val • z = x at hz
  have he : point g.1 x = r.val • point g.1 z + 0 := by
    rw [← hz,add_zero,← point_linear_apply,← point_linear_apply,map_smul]
  rw [he,placeTest_image,← hz,← add_zero (r.val • z),placeTest_image,test_kelvin]

theorem test_component (Δ : ℝ) (r : Spacing) (g : Group3) (w : Word) (i : Fin w.n) :
    Omit.spatial g.1 (Omit.internal g.2 (componentTest (N := 2) (w.l i)
      (placeTest Δ r 0 (kelvin Δ (w.f i))))) =
    g.2.sign (w.l i) • componentTest (N := 2) ((rotated g w).l i)
      (placeTest Δ r 0 (kelvin Δ ((rotated g w).f i))) := by
  apply SchwartzMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (point g.1).surjective y
  change Recovery.Letter.Restart.Symmetry.spin g.2
    (componentTest (N := 2) (w.l i) (_) ((point_linear g.1).symm (point_linear g.1 x))) =
    g.2.sign (w.l i) • componentTest (N := 2) (g.2.perm (w.l i)) (_) (point g.1 x)
  rw [LinearIsometryEquiv.symm_apply_apply,spin_component]
  exact congrArg (fun b : ℝ =>
    g.2.sign (w.l i) • b • EuclideanSpace.single (g.2.perm (w.l i)) (1:ℝ))
    (test_reflected Δ r g w i x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
