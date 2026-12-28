module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedMeasure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedBound

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Integrability and moments at arbitrary bounded chain coefficients -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ}
    {M a B L : ℝ} {w : Weight I}

theorem integrable_strain (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : Bounded T M L w) (σ : SpinConfiguration 2) :
    Integrable (fun ξ => strain ν M w T (Mesh.Grid.report T σ ξ)) (noise I) := by
  have hi := ((integrable_const (μ := noise I)
    (1 + twelfth (fun u => T.signal u σ))).add (noise_integral I).1).const_mul
      (L / 4096 * factor a B M I)
  have hm : Measurable (fun ξ => Mesh.Grid.report T σ ξ) :=
    Measurable.of_eval fun u => measurable_const.add (measurable_pi_apply u)
  exact hi.mono' ((measurable_strain hT M w).comp hm).aestronglyMeasurable
    (.of_forall (strain_report hT ha hB hM hL hw σ))

theorem root_majorant (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : Bounded T M L w) (σ : SpinConfiguration 2) :
    ‖root ν M w T σ‖ ≤ L / 4096 * factor a B M I *
      (1 + Fintype.card (I × Fin 2) * noiseMoment + twelfth (fun u => T.signal u σ)) := by
  have hi := ((integrable_const (μ := noise I)
    (1 + twelfth (fun u => T.signal u σ))).add (noise_integral I).1).const_mul
      (L / 4096 * factor a B M I)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_strain hT ha hB hM hL hw σ).norm hi (strain_report hT ha hB hM hL hw σ)).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const _) (noise_integral I).1,
    integral_const, probReal_univ, one_smul, (noise_integral I).2, add_right_comm]

theorem root_lp (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : Bounded T M L w) (hp : 1 ≤ p) (hμ : Input ν r μ) :
    MemLp (root ν M w T) p μ.toMeasure ∧
      lpNorm (root ν M w T) p μ.toMeasure ≤ L / 4096 * cost a B M I (powerPrice a B p) :=
  hT.lp_of_majorant ha hB hM hp hμ (by positivity : 0 ≤ L / 4096)
    (measurable_root hT M w) (root_majorant hT ha hB hM hL hw)

theorem centered_lp (hT : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hw : Bounded T M L w) (hp : 1 ≤ p) (hμ : Input ν r μ) :
    MemLp (centered ν (root ν M w T)) p μ.toMeasure ∧
      lpNorm (centered ν (root ν M w T)) p μ.toMeasure ≤
        2 * (L / 4096 * cost a B M I (powerPrice a B p)) :=
  centered_lp_of hp (root_lp hT ha hB hM hL hw hp (Or.inl rfl))
    (root_lp hT ha hB hM hL hw hp hμ)

theorem root_integrable (hT : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hw : Bounded T M L w) (hμ : Input ν r μ) :
    Integrable (root ν M w T) μ.toMeasure :=
  ((root_lp hT ha hB hM hL hw (p := 1) le_rfl hμ).1).integrable (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
