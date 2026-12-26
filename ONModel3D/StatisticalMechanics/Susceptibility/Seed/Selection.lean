module

public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Plane
public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Local
import ONModel3D.StatisticalMechanics.Susceptibility.Exit.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Level

/-! Apply first exit at fixed plane radii and then integrate over the
full zero-field torus. The expectation bound selects a deterministic
endpoint on the face of the smaller box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed

open Finset MeasureTheory PhaseDiagram
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open FixedCenter.Moderate.Compare (dyadic_step_ne_zero)

variable {N : ℕ+} {i j : Fin N} {β B : ℝ} {k R : ℕ} {y : Site}

theorem off (e : DyadicTorus k × Fin 3) : e.1 ≠ endpoint e := by
  intro he
  exact dyadic_step_ne_zero k e.2 (add_left_cancel
    (show e.1 + dyadicProjection k (Pi.single e.2 1) = e.1 + 0 by rw [add_zero]; exact he.symm))

theorem first_exit (hij : i ≠ j) (hβ : 0 ≤ β) (hy : dyadicProjection k y ∉ block k R) :
    2 * spinTwoPoint (torusState N β (dyadicProjection k)) y / N ≤
      β * ∑ e : DyadicTorus k × Fin 3, charge R e (expected β i j R) := by
  let ν := (torusLaw N β (dyadicProjection k)).toMeasure
  let F := Board.polar Prod.fst endpoint i j (fun _ => β) 0 (dyadicProjection k y)
  let H (e : DyadicTorus k × Fin 3) (σ : DyadicTorus k → Spin N) :=
    charge R e fun x => read β i j R x σ
  have h0 : (0 : DyadicTorus k) ∈ block k R :=
    mem_image.mpr ⟨0, mem_box_iff.mpr (by simp), map_zero _⟩
  have hF : Integrable F ν :=
    (Board.continuous_polar _ _ _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hH (e) : Integrable (H e) ν :=
    (continuous_charge β i j R e).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf (σ : DyadicTorus k → Spin N) : F σ ≤ β * ∑ e, H e σ := by
    rw [mul_sum]
    exact Exit.cut (u := Prod.fst) (v := endpoint) (J := fun _ => β) hij (fun _ => hβ)
      off h0 hy σ
  rw [← polar_torus hij]
  have hi : Integrable (fun σ => ∑ e, H e σ) ν := integrable_finsetSum _ fun e _ => hH e
  refine (integral_mono hF (hi.const_mul β) hf).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun e _ => hH e]
  exact congrArg (β * ·) (sum_congr rfl fun e _ => integral_charge β i j R e)

theorem select (hij : i ≠ j) (hβ : 0 ≤ β) (hB : β ≤ B)
    (hR : 1 ≤ R) (hy : dyadicProjection k y ∉ block k R) :
    ∃ z, rad z = R ∧ 2 * spinTwoPoint (torusState N β (dyadicProjection k)) y / N ≤
      B * (1404 * (R : ℝ) ^ 2 * expected β i j R (dyadicProjection k z)) := by
  obtain ⟨z,hz,hm⟩ := boundary_max β i j k R
  have hp := expected_nonneg hβ i j R (dyadicProjection k z)
  refine ⟨z, hz, (first_exit hij hβ hy).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (sum_charge_le hR hp hm) hβ).trans
    (mul_le_mul_of_nonneg_right hB (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed
end
