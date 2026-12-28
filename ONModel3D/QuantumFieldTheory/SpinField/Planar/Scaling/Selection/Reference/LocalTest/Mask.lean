module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Mask

/-! Transport the actual cylinder masks to the contracted prediction tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

variable (e : Estimates hk) (m : ℕ)

theorem observed_injective : Function.Injective (observation e m).embed := by
  intro x y h
  obtain ⟨f,rfl⟩ := (prediction e m).surjective x
  obtain ⟨g,rfl⟩ := (prediction e m).surjective y
  rw [observed,observed] at h
  exact congrArg (prediction e m).lift (embed_injective hk _ h)

def identify : rapid hk ≃ₗ[ℝ] (prediction e m).Test :=
  LinearEquiv.ofBijective
    ((prediction e m).lift.toLinearMap.comp (encode hk (input m)).toLinearMap)
    ⟨by
      intro f g h
      have he := congrArg (observation e m).embed h
      change (observation e m).embed ((prediction e m).lift (encode hk (input m) f)) =
        (observation e m).embed ((prediction e m).lift (encode hk (input m) g)) at he
      rw [observed,observed,embed_encode,embed_encode] at he
      exact Subtype.ext he,
    (prediction e m).surjective.comp (encode hk (input m)).surjective⟩

theorem identify_apply (f : rapid hk) : (observation e m).embed (identify e m f) = f.val :=
  (observed e m (encode hk (input m) f)).trans (embed_encode hk _ _)

theorem identify_symm (f : (prediction e m).Test) :
    ((identify e m).symm f).val = (observation e m).embed f :=
  (identify_apply e m _).symm.trans
    (congrArg (observation e m).embed ((identify e m).apply_symm_apply f))

def cylinder (S : Finset Site) (x : ↥S → A) : Module.End ℝ (prediction e m).Test :=
  (identify e m).conj ((restrict q S x).toLinearMap.restrict
    (fun f hf => cut_mem S x ⟨f,hf⟩))

theorem read_cylinder (S : Finset Site) (x : ↥S → A) (f : (prediction e m).Test) :
    (observation e m).embed (cylinder e m S x f) = cut S x ((observation e m).embed f) :=
  (identify_apply e m ⟨_,cut_mem S x ((identify e m).symm f)⟩).trans
    (congrArg (cut S x) (identify_symm e m f))

/-- The actual finite word mask on the contracted test representation. -/
def mask : Action.Mask A (prediction e m).Test where
  mark := cylinder e m
  total S f := by
    apply observed_injective e m
    rw [map_sum]
    simp_rw [read_cylinder]
    exact partition S _
  nested h x y f := by
    apply observed_injective e m
    rw [read_cylinder,read_cylinder,nested h]
    by_cases he : project h y = x
    · rw [ite_eq_left he,ite_eq_left he,read_cylinder]
    rw [ite_eq_right he,ite_eq_right he,map_zero]

theorem mask_one (S : Finset Site) (x : ↥S → A) :
    (mask e m).mark S x (prediction e m).tests.one = (prediction e m).tests.word S x := by
  apply observed_injective e m
  change (observation e m).embed (cylinder e m S x _) = _
  rw [read_cylinder,Sample.one,Sample.word]
  exact cut_one S x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
