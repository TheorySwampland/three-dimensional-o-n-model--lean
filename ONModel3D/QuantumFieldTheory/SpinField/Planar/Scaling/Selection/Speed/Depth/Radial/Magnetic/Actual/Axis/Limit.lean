module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.NormalizedPath

/-! For each output coefficient, only finitely many stationary tests
enter the substitution. Take these limits on the same finite boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis


open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open scoped Classical Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {a : ι → MvPowerSeries κ ℝ}


open Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (regular operate operate_mul operate_one generator blend blend_embed
  vectorWeight weight_jet jet_action Density weight_box)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Estimates hk) {x y : Series ι (regular hk)} [Fintype κ]


open Letter.Center.Quadrature (integrate polynomial node weight moment)
open Letter
variable {e}
    {T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    {U : Series κ (regular hk) → (κ →₀ ℕ) → Module.End ℝ (regular hk)}
    (hT : Letter.Center.Test.Predicts e T) (hU : Letter.Center.Test.Predicts e U)


include hT hU in
theorem kernel (ha : ∀ i, constantCoeff (a i) = 0) (hx : term 0 x = 0)
    (d : κ →₀ ℕ) (f : regular hk) :
    (∑ c ∈ terms ι d.degree, coeff d (c.prod fun i j => a i ^ j) • T x c f) =
      U (pull a x) d f := by
  have hy := (pull_initial a x).trans hx
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower]
  refine tendsto_nhds_unique (tendsto_finsetSum _ (fun c _ =>
    (hT x hx c f).const_smul _)) ((hU _ hy d f).congr fun n => ?_)
  have hp := posterior ha (box ha e hx hy n) (cubes.box n) (embed f)
  rw [pull_embed ha] at hp
  have he := congrArg (Series.term d) hp
  simp only [term_pull,operate,lift_embed] at he
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using (congrArg Subtype.val he).symm

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem integrate_mono {n k : ℕ} {f : ℝ → E}
    (hf : Center.Radial n f) (hn : n ≤ k) :
    integrate k f = integrate n f := by
  obtain ⟨p,hp⟩ := hf
  rw [polynomial n _ p (fun t _ => hp t),integrate]
  simp_rw [hp,smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_smul,moment k j ((mem_range_succ_iff.mp hj).trans hn)]

include hT hU in
theorem integrated (ha : ∀ i, constantCoeff (a i) = 0) (hx : term 0 x = 0)
    (d : κ →₀ ℕ) (f : regular hk) :
    (∑ c ∈ terms ι d.degree, coeff d (c.prod fun i j => a i ^ j) • Center.average T x c f) =
      Center.average U (pull a x) d f := by
  have hh (s : ℝ) := kernel hT hU ha (Center.scale_zero s hx) d f
  have hc (s) : pull a (Center.scale s x) = Center.scale s (pull a x) :=
    pull_linear _ _ _
  have hw (c : ι →₀ ℕ) :
      Center.Radial c.degree (fun s => T (Center.scale s x) c f) :=
    Insertion.Variation.posterior_radial (h := fun s j => term j (Center.scale s x))
      (fun s => Center.scale_zero s hx) (LocalTest.scale_radial hx)
      (fun s => hT _ (Center.scale_zero s hx)) f c
  simp_rw [hc] at hh
  simp only [Center.average,integrate,LinearMap.sum_apply,LinearMap.smul_apply]
  conv_rhs =>
    simp only [← hh,smul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun c hc' => ?_
  have hu := integrate_mono (hw c) (mem_terms.mp hc')
  unfold integrate at hu
  rw [← hu,smul_sum]
  exact sum_congr rfl fun j _ => smul_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
