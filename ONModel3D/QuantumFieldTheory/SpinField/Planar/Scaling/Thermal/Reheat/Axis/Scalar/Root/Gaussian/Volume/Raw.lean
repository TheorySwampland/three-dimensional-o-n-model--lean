module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Score
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedMoment

/-! Free-volume moments of a report computed from the full thermal
prior. Only the unperturbed signal needs a second channel estimate.
The centering and all Gaussian scores use the full prior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Grid (Law Included dimension factor noiseMoment twelfth noise)
open Response.Root (chain strain root Bounded Weight)

variable {I : Type} [Fintype I] {T : Grid.Table I} {ν μ : Law}
    {a B L M : ℝ} {w : Weight I}

open Grid (centered cost powerPrice momentPrice)
open Response.Root (raw)
open scoped ENNReal

variable {p : ℕ} {D : ℝ}

theorem centered_bound (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : Bounded T M L w) (hp : 1 ≤ p) (hD : dimension I ≤ D * M ^ 3)
    (hS : ∀ u, Posterior.Controlled ν a B (T.signal u))
    (hV : ∀ i b j, Posterior.Controlled ν a B (T.velocity i b j))
    (hU : ∀ u, Posterior.Controlled μ a B (T.signal u))
    (hm : Measurable (root ν M w T)) :
    MemLp (centered ν (root ν M w T)) p μ.toMeasure ∧
      lpNorm (centered ν (root ν M w T)) p μ.toMeasure ≤
        3 * (L / 4096) * momentPrice a B D p * M ^ 24 := by
  have hf : 0 ≤ L / 4096 * factor a B M I :=
    mul_nonneg (by positivity) (Grid.factor_nonneg ha hB hM I)
  have hh {ρ : Law} (hρ : ∀ u, Posterior.Controlled ρ a B (T.signal u)) :=
    Grid.Difference.majorant_lp ha hB hp hf hρ hρ hρ hm (fun σ =>
      (report_bound ha hB hM hL hw hS hV σ).trans
        (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (Grid.twelfth_nonneg _)).trans
          (le_add_of_nonneg_right (Grid.twelfth_nonneg _))) hf))
  obtain ⟨hi,he⟩ := Grid.centered_lp_of hp (hh hS) (hh hU)
  refine ⟨hi,he.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (Grid.cost_poly ha hB hM hD p)
    (by positivity : 0 ≤ 3 * (L/4096))
  unfold cost at h
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

theorem average_bound {Ω : Type} [MeasurableSpace Ω] {X : Ω → Grid.Table I}
    {V : Ω → Weight I} {ℓ K : ℝ} (π : ProbabilityMeasure Ω)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hp : 1 ≤ p) (hD : dimension I ≤ D * M ^ 3) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (hX : Grid.MeasurablePlan M X) (hw : ∀ ω, Bounded (X ω) M L (V ω))
    (hm : ∀ n i b, Measurable fun ω => V ω n i b)
    (hS : ∀ ω u, Posterior.Controlled ν a B ((X ω).signal u))
    (hV : ∀ ω i b j, Posterior.Controlled ν a B ((X ω).velocity i b j))
    (hU : ∀ ω u, Posterior.Controlled μ a B ((X ω).signal u)) :
    MemLp (raw ν ℓ M K π X V) p μ.toMeasure ∧
      lpNorm (raw ν ℓ M K π X V) p μ.toMeasure ≤
        K * ℓ⁻¹ ^ 3 * (3 * (L / 4096) * momentPrice a B D p * M ^ 24) := by
  let F := fun ω => centered ν (root ν M (V ω) (X ω))
  have hF := Response.Root.measurable_centered_with (V := V) ν hX hm
  have hR := Response.Root.measurable_root_with (V := V) ν hX hm
  have hc := Grid.momentPrice_pos ha hB
    (pos_of_mul_pos_left ((Grid.dimension_pos I).trans_le hD) (by positivity)) p
  obtain ⟨h₁,h₂⟩ := Grid.joint_moment (π := π.toMeasure) (F := F)
    hp (by positivity : 0 ≤ 3 * (L / 4096) * momentPrice a B D p * M ^ 24) hF
    (fun ω => centered_bound ha hB hM hL (hw ω) hp hD (hS ω) (hV ω) (hU ω)
      (hR.comp (measurable_const.prodMk measurable_id)))
  obtain ⟨hi,he⟩ := Response.Root.mean_le π (F := F) hp hF h₁
  refine ⟨hi.const_smul (K * ℓ⁻¹ ^ 3),?_⟩
  change lpNorm ((K * ℓ⁻¹ ^ 3) • (fun σ => ∫ ω, F ω σ ∂π.toMeasure)) p μ.toMeasure ≤ _
  rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ K * ℓ⁻¹ ^ 3)]
  exact mul_le_mul_of_nonneg_left (he.trans h₂) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
