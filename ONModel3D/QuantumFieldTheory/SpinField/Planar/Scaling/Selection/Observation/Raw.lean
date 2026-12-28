module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Differentiate the actual lattice sum at positive real spacings. A local
summable majorant for the differentiated test covers noncompact probes too. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical OrderedPhase Filter QFTInfra.Foundation
open Speed (spacing)
open scoped InnerProductSpace Topology

variable {S : LatticeFamily} (i : Fin 2) (f : RealTest) (σ : SpinConfiguration 2)

def sample (S : LatticeFamily) (i : Fin 2) (f : RealTest) (t : ℝ) (σ : SpinConfiguration 2) :=
  S (spacing t) σ (componentTest i f)

theorem continuous_sample (hS : IsRawField S) :
    Continuous (Function.uncurry (sample S i f)) :=
  (continuous_raw_eval hS (componentTest i f)).comp
    ((continuous_spacing.comp continuous_fst).prodMk continuous_snd)

private def term (x : Site) (s : ℝ) :=
  (spacing s).val ^ 3 * f ((spacing s).val • (fun j => (x j : ℝ) : Point 2)) * (σ x).val i

private theorem term_eq (x : Site) (s : ℝ) :
    term i f σ x s = (spacing s).val ^ 3 *
      ⟪componentTest (N := 2) i f (samplePoint (inverseMesh (spacing s)) x), (σ x).val⟫_ℝ := by
  rw [inner_componentTest (N := 2) i f, samplePoint_inverseMesh, ← mul_assoc]
  rfl

private theorem sum_term (hS : IsRawField S) (t : ℝ) :
    HasSum (fun x => term i f σ x t) (sample S i f t σ) := by
  apply ((hS (spacing t)).2 σ (componentTest i f)).congr_fun
  intro x
  rw [term_eq, samplePoint_inverseMesh, mul_one]

private theorem weight_bound {s t : ℝ} (hst : s ≤ t) (x : Site) :
    sampleWeight (inverseMesh (spacing s)) x ≤ sampleWeight (inverseMesh (spacing t)) x := by
  by_cases hx : x = 0
  · simp [hx, sampleWeight]
  have ht : 0 < ‖samplePoint (inverseMesh (spacing t)) x‖ :=
    norm_pos_iff.mpr fun he => hx (samplePoint_injective _ (he.trans (samplePoint_zero _).symm))
  simp only [sampleWeight, Function.update_of_ne hx]
  apply pow_le_pow_left₀ (by positivity) (inv_anti₀ ht _) _
  have he (u : ℝ) : samplePoint (inverseMesh (spacing u)) x =
      (spacing u).val • (fun j => (x j : ℝ) : Point 2) := samplePoint_inverseMesh _ _
  rw [he, he, norm_smul_of_nonneg (spacing t).property.le,
    norm_smul_of_nonneg (spacing s).property.le]
  exact mul_le_mul_of_nonneg_right (spacing_antitone hst) (norm_nonneg _)

private theorem summable_bound (t : ℝ) :
    ∃ u : Site → ℝ, Summable u ∧ ∀ x, ∀ s ∈ Set.Ioo (t - 1) (t + 1), ‖term i f σ x s‖ ≤ u x := by
  let F := componentTest (N := 2) i f
  refine ⟨_, ((summable_sampleWeight (inverseMesh (spacing (t + 1)))).mul_right
    (sampleSeminorm 2 F)).mul_left ((spacing (t - 1)).val ^ 3), ?_⟩
  intro x s hs
  rw [term_eq, norm_mul, Real.norm_of_nonneg (pow_nonneg (spacing s).property.le _)]
  refine mul_le_mul (pow_le_pow_left₀ (spacing s).property.le (spacing_antitone hs.1.le) 3)
    ?_ (norm_nonneg _) (pow_nonneg (spacing (t - 1)).property.le _)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_eq_of_mem_sphere, mul_one]
  exact (norm_sample_le _ x F).trans
    (mul_le_mul_of_nonneg_right (weight_bound hs.2.le x) (apply_nonneg _ F))

/-- Logarithmic differentiation replaces the entire test by its generator. -/
theorem hasDerivAt_sample (hS : IsRawField S) (t : ℝ) :
    HasDerivAt (fun s => sample S i f s σ) (sample S i (generator f) t σ) t := by
  obtain ⟨u, hu, hb⟩ := summable_bound i (generator f) σ t
  have ht : t ∈ Set.Ioo (t - 1) (t + 1) := ⟨sub_lt_self _ one_pos, lt_add_one _⟩
  have hd (x : Site) (s : ℝ) : HasDerivAt (term i f σ x) (term i (generator f) σ x s) s :=
    (hasDerivAt_density f (fun j => (x j : ℝ)) s).mul_const ((σ x).val i)
  have he := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun x s _ => hd x s) hb ht (sum_term i f σ hS t).summable ht
  rw [(sum_term i (generator f) σ hS t).tsum_eq] at he
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun s => (sum_term i f σ hS s).tsum_eq.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
