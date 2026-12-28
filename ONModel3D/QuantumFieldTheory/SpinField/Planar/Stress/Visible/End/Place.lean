module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation

/-! Translation and positive dilation of real windows. The same primary
factor is used in every spin component, with the Jacobian already
included in the action on test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

variable {r : Spacing} {x : Point 2}

def placeTest (Δ : ℝ) (r : Spacing) (x : Point 2) : RealTest →L[ℝ] RealTest :=
  r.val ^ (Δ - 3) • (SchwartzMap.compSubConstCLM ℝ x).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Dilation.space r).symm)

theorem placeTest_apply (Δ : ℝ) (r : Spacing) (x : Point 2) (f : RealTest) (y : Point 2) :
    placeTest Δ r x f y = r.val ^ (Δ - 3) * f ((Dilation.space r).symm (y - x)) := rfl

theorem placeTest_image (Δ : ℝ) (r : Spacing) (x : Point 2) (f : RealTest) (y : Point 2) :
    placeTest Δ r x f (r.val • y + x) = r.val ^ (Δ - 3) * f y := by
  rw [placeTest_apply, add_sub_cancel_right]
  change _ * f ((Dilation.space r).symm (Dilation.space r y)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem placeTest_compact (Δ : ℝ) (r : Spacing) (x : Point 2) {f : RealTest}
    (hf : HasCompactSupport ⇑f) : HasCompactSupport ⇑(placeTest Δ r x f) :=
  ((hf.comp_homeomorph (Dilation.space r).symm.toHomeomorph).comp_homeomorph
    (Homeomorph.subRight x)).comp_left (g := fun z : ℝ => r.val ^ (Δ - 3) * z) (mul_zero _)

theorem placeTest_support (Δ : ℝ) (r : Spacing) (x : Point 2) {f : RealTest}
    (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(placeTest Δ r x f) ⊆ (fun y => r.val • y + x) '' tsupport ⇑f := by
  have hh : Continuous (fun y : Point 2 => r.val • y + x) := by fun_prop
  refine closure_minimal ?_ (hf.image hh).isClosed
  intro y hy
  let v := (Dilation.space r).symm (y - x)
  have he : r.val • v + x = y := by
    change Dilation.space r ((Dilation.space r).symm _) + x = _
    rw [ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
  refine ⟨v, subset_tsupport f ?_, he⟩
  have hn := Function.mem_support.mp hy
  rw [placeTest_apply] at hn
  exact (mul_ne_zero_iff.mp hn).2

def Block.place (a : Block) (Δ : ℝ) (r : Spacing) (x : Point 2) : Block :=
  a.map (placeTest Δ r x)

theorem Block.compact.place {a : Block} (ha : a.compact) (Δ : ℝ) (r : Spacing)
    (x : Point 2) : (a.place Δ r x).compact :=
  fun i => placeTest_compact _ _ _ (ha i)

theorem Block.place_law (hc : ConformalLaw μ Δ) {a : Block}
    (ha : a.compact) (r : Spacing) (x : Point 2) :
    SameLaw μ a.tests (a.place Δ r x).tests := by
  obtain ⟨g, hg, hw⟩ := (hc a.n a.tests (Block.tests_compact ha)).1 1 x r.val (by simp) r.property
  have he : (a.place Δ r x).tests = g := by
    funext i
    apply SchwartzMap.ext
    intro y
    obtain ⟨v, hv⟩ := (Dilation.space r).surjective (y-x)
    change r.val • v = y-x at hv
    have he' := hw i v
    rw [Matrix.one_mulVec] at he'
    rw [← eq_sub_iff_add_eq.mp hv, he']
    change placeTest Δ r x (a.f i) (r.val • v + x) •
      EuclideanSpace.single (a.l i) (1 : ℝ) =
      r.val ^ (Δ - 3) • (a.f i v • EuclideanSpace.single (a.l i) (1 : ℝ))
    rw [placeTest_image, mul_smul]
  rw [he]
  exact hg

def Table.place (A : Table ι) (Δ : ℝ) (r : Spacing) (x : Point 2) : Table ι :=
  A.map (placeTest Δ r x)

theorem Table.compact.place {A : Table ι} (ha : A.compact) (Δ : ℝ)
    (r : Spacing) (x : Point 2) : (A.place Δ r x).compact :=
  fun i => (ha i).place Δ r x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
