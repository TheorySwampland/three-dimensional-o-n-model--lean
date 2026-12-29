module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Translation.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Flux

/-! # Reading a graded coefficient as a spatial sum

Every summand has its own regular spatial limit. The finite Euler
identity identifies their degree-weighted sum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Translation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Variation

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {e : Estimates hk} {ι : Type*} [DecidableEq ι] {h : Row ι hk} {h₀ : h 0 = 0}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}



open Restart.Layer (potential shiftMap)

theorem graded_sum (he : Screen e) (hh : Homogeneous q)
    (ht : Approaches (finiteWeights e h h₀) cubes.box T) (f : regular hk) (d : ι →₀ ℕ) :
    ∃ G : (ι →₀ ℕ) × (ι →₀ ℕ) → regular hk,
      (∀ a, HasSum (fun x => (covariance T f (shiftMap hk hh x (h a.1)) a.2).val)
        (G a).val) ∧
      (d.degree:ℝ) • T d f = ∑ a ∈ antidiagonal d, (a.1.degree:ℝ) • G a := by
  choose G hG hz using fun a : (ι →₀ ℕ) × (ι →₀ ℕ) =>
    (absolute he hh ht f (h a.1) a.2).2
  refine ⟨G,hG,Subtype.ext ?_⟩
  let u (n : ℕ) (a : (ι →₀ ℕ) × (ι →₀ ℕ)) :=
    covariance (evaluation (finiteWeights e h h₀ n) (cubes.box n)) f
      (potential hk n (h a.1)) a.2
  have hu (a) : Tendsto (fun n => (u n a).val) atTop (𝓝 (G a).val) := by
    have hr := (hz a).tends.add (tendsto_const_nhds (x := (G a).val))
    simpa only [sub_add_cancel,zero_add] using hr
  have hf := (ht d f).const_smul (d.degree:ℝ)
  have hg := tendsto_finsetSum (antidiagonal d) fun a _ => (hu a).const_smul (a.1.degree:ℝ)
  change (d.degree:ℝ) • (T d f).val = _
  rw [Submodule.coe_sum]
  refine tendsto_nhds_unique hf (hg.congr' ?_)
  refine Eventually.of_forall fun n => ?_
  have hw := euler e (cubes.box n) (fun a => potential hk n (h a))
    (by rw [h₀,Restart.Layer.potential_zero]) f d
  have ha := congrArg (fun z : regular hk => z.val) hw.symm
  rw [Submodule.coe_sum] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Translation
end
