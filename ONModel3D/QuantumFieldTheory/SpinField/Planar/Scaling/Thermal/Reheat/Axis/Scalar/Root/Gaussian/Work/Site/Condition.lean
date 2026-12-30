module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row

/-! Condition a fixed thermal word on the public sensor table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stokes

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response
open Response.Root (Weight Joint entry root Scale displacement measurable_displacement displacement_le raw)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential full localPair plan velocity)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {β : ℝ}
variable {P : Grid.Plan} {ν : Grid.Law} {M : ℝ} {V : P.Ω → Weight P.I} {X : Observable}

theorem joint_condition (hj : Joint P ν M V)
    (hν : Detect.Row β ν) (a : Site) (hX : Continuous X) :
    Integrable (entry P ν M V a X) P.law.toMeasure ∧
      (∫ t, entry P ν M V a X t ∂P.law.toMeasure) =
      ∫ σ, (∫ t, Grid.centered ν (root ν M (V t) (P.data t)) (moveSpin a σ) ∂P.law.toMeasure) *
        X σ ∂ν.toMeasure := by
  let F (t : P.Ω) (σ : SpinConfiguration 2) :=
    Grid.centered ν (root ν M (V t) (P.data t)) (moveSpin a σ) * X σ
  have hp := (MeasurePreserving.id P.law.toMeasure).prod (hν.reflected.stationary a)
  obtain ⟨D, hd⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  have hi : Integrable F.uncurry (P.law.toMeasure.prod ν.toMeasure) :=
    (hp.integrable_comp_of_integrable hj.joint).mul_bdd
      (hX.measurable.comp measurable_snd).aestronglyMeasurable (c := D)
      (.of_forall fun p => hd _ (Set.mem_univ p.2))
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  simp only [F, integral_mul_const]

variable {k n : ℕ} {h d C : ℝ} {A : Potential}

theorem condition (s : Scale n d h) (hν : Detect.Row β ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hv : Flux.Regular (Flux.field (velocity A)) C) (a : Site)
    {X : Observable} (hX : Continuous X) :
    let M := Mesh.depth d h
    let G := localPair ν W H k n h M A a X
    Integrable G (Grid.Net.law H).toMeasure ∧
      (mesh n).val ^ 3 * (∫ σ, full ν W H k n h M A a (moveSpin a σ) * X σ ∂ν.toMeasure) =
      (k:ℝ)^3 * (n*h)⁻¹ ^ 3 * ∫ t, G t ∂(Grid.Net.law H).toMeasure := by
  let o := position (mesh n) a
  obtain ⟨B,hB,hp⟩ := Gaussian.valid W ν H (n*h) (by linarith only [hk] : 1 ≤ (k:ℝ)) s.depth
  have hj := (plan hp one_pos hB s.depth s.spacing (measurable_displacement H n)
    (displacement_le H s.positive s.length) s.small hv o).1
  obtain ⟨hi,he⟩ := joint_condition hj hν a hX
  refine ⟨hi,?_⟩
  refine Eq.trans ?_ (congrArg ((k:ℝ)^3 * (n*h)⁻¹ ^ 3 * ·) he.symm)
  simp only [full,Pi.smul_apply,smul_eq_mul,raw,mul_assoc,integral_const_mul,o]
  have hn := s.positive
  rw [mesh_val hn]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stokes
end
