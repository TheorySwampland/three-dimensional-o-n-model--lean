module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BlockReading
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Shift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The even cube and the tail projection of a single-site reading,
continuity/marginal.md, lines 38–42. Each even translate has the same
projection, so the L¹ contraction applies to every cube with that target. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory QuantumFieldTheory.SpinField.Critical.Tail
open Periodic (cube cube_nonempty)
open scoped Topology

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {W : Spin N → ℝ} {m : ℝ}

theorem tail_eq_of_even_mean (ht : IsTranslationInvariant μ) (hW : Continuous W)
    (hfix : ∀ x : Site,
      Joining.P μ ⟨fun σ => W (σ 0), hW.comp (continuous_apply 0)⟩ ∘ shift (x+x)
        =ᵐ[μ.toMeasure] Joining.P μ ⟨fun σ => W (σ 0), hW.comp (continuous_apply 0)⟩)
    (hmean : Tendsto (fun a => ∫ σ, |blockReading (evenCube a) W σ - m| ∂μ.toMeasure)
      atTop (𝓝 0)) :
    Joining.P μ ⟨fun σ => W (σ 0), hW.comp (continuous_apply 0)⟩
      =ᵐ[μ.toMeasure] fun _ => m := by
  let F : C(SpinConfiguration N,ℝ) := ⟨fun σ => W (σ 0), hW.comp (continuous_apply 0)⟩
  let G (x : Site) : SpinConfiguration N → ℝ := Joining.translate (x+x) F
  have hi (x) : Integrable (G x) μ.toMeasure :=
    (Joining.translate (x+x) F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hx (x) : μ.toMeasure[G x | Joining.exterior N] =ᵐ[μ.toMeasure] Joining.P μ F :=
    (Joining.P_shift ht (x+x) F).trans (hfix x)
  have hproj (a) : μ.toMeasure[blockReading (evenCube a) W | Joining.exterior N]
      =ᵐ[μ.toMeasure] Joining.P μ F := by
    have he : blockReading (evenCube a) W =
        ((cube a).card : ℝ)⁻¹ • ∑ x ∈ cube a, G x := by
      funext σ
      simp only [blockReading_evenCube, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        G, Joining.translate_apply, F, ContinuousMap.coe_mk, shift, add_zero]
    have hcard : ((cube a).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (cube_nonempty a).card_pos).ne'
    have hall : ∀ᵐ σ ∂μ.toMeasure, ∀ x ∈ cube a,
        μ.toMeasure[G x | Joining.exterior N] σ = Joining.P μ F σ :=
      (eventually_all_finset _).mpr fun x _ => hx x
    rw [he]
    refine (condExp_smul _ _ _).trans ?_
    filter_upwards [condExp_finsetSum (s := cube a) (f := G) (fun x _ => hi x)
      (Joining.exterior N), hall] with σ hσ hs
    rw [Pi.smul_apply, smul_eq_mul, hσ, Finset.sum_apply, Finset.sum_congr rfl hs,
      Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]
  have hle (a) : (∫ σ, |Joining.P μ F σ - m| ∂μ.toMeasure) ≤
      ∫ σ, |blockReading (evenCube a) W σ - m| ∂μ.toMeasure := by
    have hb : Integrable (blockReading (evenCube a) W) μ.toMeasure :=
      (continuous_blockReading _ hW).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hd := condExp_sub hb (integrable_const m) (Joining.exterior N)
    rw [condExp_const (Joining.exterior_le N)] at hd
    have h := integral_norm_condExp_le (μ := μ.toMeasure) (m := Joining.exterior N)
      (blockReading (evenCube a) W - fun _ => m)
    simp only [Real.norm_eq_abs, Pi.sub_apply] at h
    refine le_trans (le_of_eq (integral_congr_ae ?_)) h
    filter_upwards [hd, hproj a] with σ hσ hσ'
    rw [hσ, Pi.sub_apply, hσ']
  have hz := le_antisymm (ge_of_tendsto hmean (Eventually.of_forall hle))
    (integral_nonneg fun _ => abs_nonneg _)
  have hI := ((Joining.P_memLp μ F).integrable (by norm_num)).sub (integrable_const m)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hI.abs).mp hz
  exact hzero.mono fun _ h => sub_eq_zero.mp (abs_eq_zero.mp h)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
