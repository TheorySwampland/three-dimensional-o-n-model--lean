module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary

/-! Moving finite tests may be passed through a limiting row.
This includes the probability term of the moving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Actual.Reverse (Row)
variable {F : ∀ i, Actual.Reverse.Row A (s i)} {g : Module.Dual ℝ (regular hk)}

open Meet.Restart.Layer (average law_integral)
open Chain.Scale.Report.Gain.Carrier.Balance (table_integral)

theorem Realizes.vary (h : Realizes l F g)
    {f : I → Test A n} {f₀ : Test A n} (hf : ∀ y, Tendsto (fun i => f i y) l (𝓝 (f₀ y))) :
    Tendsto (fun i => sample F n i (f i)) l (𝓝 (g (inject hk n f₀))) := by
  let e (y : Recovery.Letter.Word A n) : Test A n := Pi.single y 1
  have he (f : Test A n) : f = ∑ y, f y • e y := by
    funext x
    simp [e,Pi.single_apply]
  have ht := tendsto_finsetSum univ fun y _ => (hf y).smul (h n (e y))
  rw [he f₀,map_sum,map_sum]
  simp only [map_smul]
  refine ht.congr' (.of_forall fun i => ?_)
  conv_rhs => dsimp only; rw [he (f i),map_sum]
  simp only [map_smul]

theorem average_follows (hk : K.push q = q) (hs : Tendsto s l atTop)
    (h : Base l p q) :
    Realizes l (fun i => Update.average (h.positive i) (s i)) (average hk) := by
  intro n f
  have hw : average hk (inject hk n f) = (Meet.Taylor.table q h.limit (box n)).mean f := by
    change (source hk).law ((Hilbert.tests q).expand (box n) f) = _
    rw [law_integral,table_integral]
    exact integral_congr_ae (Meet.Terminal.evaluate_word q (box n) f)
  rw [hw]
  refine (h.mean (S := box n) (f := fun _ => f) (g := f) fun _ => tendsto_const_nhds).congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop n)] with i hi
  rw [sample_apply _ hi,Update.average_apply,table_integral,table_integral]
  rfl

theorem Realizes.smul (h : Realizes l F g) (c : ℝ) :
    Realizes l (fun i => c • F i) (c • g) := by
  intro n f
  rw [LinearMap.smul_apply]
  refine ((h n f).const_smul c).congr' (.of_forall fun i => ?_)
  by_cases hi : n ≤ s i <;> simp [sample,hi]

theorem Realizes.sum {J : Type*} (S : Finset J)
    {V : J → ∀ i, Actual.Reverse.Row A (s i)} {W : J → Module.Dual ℝ (regular hk)}
    (h : ∀ j ∈ S, Realizes l (V j) (W j)) :
    Realizes l (fun i => ∑ j ∈ S, V j i) (∑ j ∈ S, W j) := by
  intro n f
  rw [LinearMap.sum_apply]
  refine (tendsto_finsetSum S fun j hj => h j hj n f).congr' (.of_forall fun i => ?_)
  by_cases hi : n ≤ s i <;> simp [sample,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
