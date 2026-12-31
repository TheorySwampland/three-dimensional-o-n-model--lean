module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.WeightMotion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Perturbation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Linear

/-! A directional substitution commutes with Boltzmann weights of
the full sum over the children of an observed box. -/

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


omit [Fintype κ] in
theorem pull_blend (ha : ∀ i, constantCoeff (a i) = 0)
    (x y : Series ι (regular hk)) : pull a (blend x y) = blend (pull a x) (pull a y) := by
  unfold blend operate
  refine pull_lift ha (fun f => ?_) y
  change pull a (blend x (embed f)) = blend (pull a x) (embed f)
  rw [blend_embed,blend_embed,pull_linear]

theorem pull_power (ha : ∀ i, constantCoeff (a i) = 0)
    (x y : Series ι (regular hk)) (n : ℕ) :
    pull a (operate ((generator (fun d => term d x))^n) y) =
      operate ((generator (fun d => term d (pull a x)))^n) (pull a y) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,operate_one,operate_one]
  | succ n ih =>
    rw [pow_succ',pow_succ',operate_mul,operate_mul]
    exact (pull_blend ha x _).trans (congrArg (blend (pull a x)) ih)

theorem pull_jet (ha : ∀ i, constantCoeff (a i) = 0)
    (x y : Series ι (regular hk)) (N : ℕ) :
    pull a (operate (LocalTest.jet (fun d => term d x) N) y) =
      operate (LocalTest.jet (fun d => term d (pull a x)) N) (pull a y) := by
  apply Series.ext
  intro d
  rw [term_pull,jet_action]
  simp_rw [jet_action,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← pull_power ha x y n,term_pull,smul_sum]
  exact sum_congr rfl fun c _ => smul_comm _ _ _

theorem pull_weight (ha : ∀ i, constantCoeff (a i) = 0)
    (hx : term 0 x = 0) (hy : term 0 (pull a x) = 0) :
    pull a (operate (vectorWeight e x hx).operator (embed ⟨_,LocalTest.regular_one e⟩)) =
      operate (vectorWeight e (pull a x) hy).operator (embed ⟨_,LocalTest.regular_one e⟩) := by
  apply Series.ext
  intro d
  rw [weight_jet _ _ hy d d.degree le_rfl]
  conv_rhs => rw [← pull_embed ha (⟨_,LocalTest.regular_one e⟩ : regular hk)]
  rw [← pull_jet ha x,term_pull,term_pull]
  refine sum_congr rfl fun c hc => ?_
  rw [weight_jet _ _ hx c d.degree (mem_terms.mp hc)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
