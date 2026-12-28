module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Mean

/-! Averaging one local root against fixed magnetic signals. The spin
translation is inside the rooted reading, while the two external
signals are kept at their original physical positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin


variable {P : Grid.Plan} {ν : Grid.Law} {M : ℝ} {V : P.Ω → Weight P.I} {X : Observable}

def entry (P : Grid.Plan) (ν : Grid.Law) (M : ℝ) (V : P.Ω → Weight P.I)
    (a : Site) (X : Observable) (t : P.Ω) : ℝ :=
  ∫ σ, Grid.centered ν (root ν M (V t) (P.data t)) (moveSpin a σ) * X σ ∂ν.toMeasure

theorem Joint.condition (hj : Joint P ν M V)
    (hν : IsFreeBoundaryState betaChi ν) (a : Site) (hX : Continuous X) :
    Integrable (entry P ν M V a X) P.law.toMeasure ∧
      (∫ t, entry P ν M V a X t ∂P.law.toMeasure) =
      ∫ σ, (∫ t, Grid.centered ν (root ν M (V t) (P.data t)) (moveSpin a σ) ∂P.law.toMeasure) *
        X σ ∂ν.toMeasure := by
  let F (t : P.Ω) (σ : SpinConfiguration 2) :=
    Grid.centered ν (root ν M (V t) (P.data t)) (moveSpin a σ) * X σ
  have hp := (MeasurePreserving.id P.law.toMeasure).prod ((Threshold.reflected hν).1.stationary a)
  obtain ⟨D, hd⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  have hi : Integrable F.uncurry (P.law.toMeasure.prod ν.toMeasure) :=
    (hp.integrable_comp_of_integrable hj.joint).mul_bdd
      (hX.measurable.comp measurable_snd).aestronglyMeasurable (c := D)
      (.of_forall fun p => hd _ (Set.mem_univ p.2))
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  simp only [F, integral_mul_const]

variable {k n : ℕ} {A h : ℝ}

def localPair (ν : Grid.Law) (W : Grid.Window) (H : Grid.Marks) (k n : ℕ) (h M : ℝ)
    (u : Test) (a : Site) (X : Observable) : Grid.Net.Public H → ℝ :=
  let P := Grid.Net.plan W ν H k (n*h) M
  entry P ν M (fullWeights P (displacement H n) h (position (mesh n) a) u.stream) a X

theorem Scale.condition (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ))
    (u : Test) (a : Site) (hX : Continuous X) :
    let M := Mesh.depth A h
    let G := localPair ν W H k n h M u a X
    Integrable G (Grid.Net.law H).toMeasure ∧
      (mesh n).val ^ 3 * (∫ σ, full ν W H k n h M u a (moveSpin a σ) * X σ ∂ν.toMeasure) =
      (k:ℝ)^3 * (n*h)⁻¹ ^ 3 * ∫ t, G t ∂(Grid.Net.law H).toMeasure := by
  let o := position (mesh n) a
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hj := full_joint (Grid.Net.valid_plan W H hν hk s.length s.depth)
    (Signal.rate_pos _) hB s.depth s.spacing (measurable_displacement H n)
    (displacement_le H s.positive s.length) s.small u o
  obtain ⟨hi, he⟩ := hj.condition hν a hX
  refine ⟨hi, ?_⟩
  refine Eq.trans ?_ (congrArg ((k:ℝ)^3 * (n*h)⁻¹ ^ 3 * ·) he.symm)
  simp only [full, Pi.smul_apply, smul_eq_mul, raw, mul_assoc, integral_const_mul, o]
  have hn := s.positive
  rw [mesh_val hn]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
