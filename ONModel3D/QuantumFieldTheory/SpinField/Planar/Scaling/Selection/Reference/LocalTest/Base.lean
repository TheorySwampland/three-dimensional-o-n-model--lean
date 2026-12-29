module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Parent

/-! Stationary conditional identities on the prediction space at order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

variable (e : Estimates hk) (m : ℕ)

def projection (i : Site) : Module.End ℝ (prediction e m).Test :=
  (identify e m).conj ((condition q i).toLinearMap.restrict
    (fun f hf => condition_mem e i ⟨f,hf⟩))

theorem read_projection (i : Site) (f : (prediction e m).Test) :
    (observation e m).embed (projection e m i f) =
      condition q i ((observation e m).embed f) :=
  (identify_apply e m ⟨_,condition_mem e i ((identify e m).symm f)⟩).trans
    (congrArg (condition q i) (identify_symm e m f))

theorem read_predict (f : (prediction e m).Test) :
    (observation e m).embed ((prediction e m).predict f) =
      step hk ((observation e m).embed f) := by
  obtain ⟨g,rfl⟩ := (prediction e m).surjective f
  rw [Prediction.predict_lift,observed,observed]
  exact embed_move e (input m) g

theorem read_mark (S : Finset Site) (x : ↥S → A) (f : (prediction e m).Test) :
    (observation e m).embed ((mask e m).mark S x f) =
      (indicator q).mark S x ((observation e m).embed f) := read_cylinder e m S x f

theorem read_pull (S : Finset Site) (x : ↥S → A) (f : (prediction e m).Test) :
    (observation e m).embed ((mask e m).pull K S x f) =
      (indicator q).pull K S x ((observation e m).embed f) := by
  simp only [Action.Mask.pull,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,read_mark]

theorem projection_one (i : Site) :
    projection e m i (prediction e m).tests.one = (prediction e m).tests.one := by
  apply observed_injective e m
  rw [read_projection,Sample.one]
  exact condition_one i

theorem projection_twice (i : Site) (f : (prediction e m).Test) :
    projection e m i (projection e m i f) = projection e m i f := by
  apply observed_injective e m
  rw [read_projection,read_projection,condition_twice]

theorem projection_cut {i : Site} {S : Finset Site} (h : i ∉ S)
    (x : ↥S → A) (f : (prediction e m).Test) :
    projection e m i ((mask e m).mark S x f) =
      (mask e m).mark S x (projection e m i f) := by
  apply observed_injective e m
  rw [read_projection,read_mark,read_mark,read_projection]
  exact condition_cut h x _

theorem projection_insert (i : Site) (x : ↥({i} : Finset Site) → A)
    (f : (prediction e m).Test) :
    projection e m i ((mask e m).mark {i} x ((prediction e m).predict f)) =
      projection e m i ((prediction e m).predict ((mask e m).pull K {i} x f)) := by
  apply observed_injective e m
  rw [read_projection,read_mark,read_predict,read_projection,read_predict,read_pull]
  exact insertion hk i x _

theorem projection_erase (hc : Mixing.Interior K) (i : Site) (f : (prediction e m).Test) :
    projection e m (parent K i) ((prediction e m).predict (projection e m i f)) =
      projection e m (parent K i) ((prediction e m).predict f) := by
  apply observed_injective e m
  rw [read_projection,read_predict,read_projection,read_projection,read_predict]
  exact erase_parent hk hc i _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
