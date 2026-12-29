module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Count

/-! # One step of norm accuracy suffices for a positive heat gap -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

open Ultra

variable {U : Ultrafilter ℕ} {t : ℕ → ℝ}

/-- Every positive physical gap eventually contains a full transfer step. -/
theorem eventually_count (ht : Tendsto t U atTop) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ i in U, 1 ≤ count t s i := by
  have hr := (Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two
  have hl := (Frequency.order_limit hs).comp hr
  refine (hl.eventually (eventually_ge_atTop (1:ℕ))).mono ?_
  intro i hi
  change 1 ≤ ⌊s * (Real.exp (t i)/2)⌋₊ at hi
  rwa [count,Energy.ticks,mul_comm]

private theorem first_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} (ha : ‖A‖ ≤ 1) (x y : H) {n : ℕ} (hn : 1 ≤ n) :
    ‖(A ^ n) x - (A ^ n) y‖ ≤ ‖A x - A y‖ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,← map_sub]
  exact ((A ^ m).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Energy.contract_pow ha m))

theorem replace_after_step (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    {s : ℝ} (hs : 0 < s) (x y : sections (family ν))
    (h : Tendsto (fun i => ‖step hν (x.val i) - step hν (y.val i)‖) U (𝓝 0)) :
    vector U (act (wholePower (step hν) (step_norm hν) (count t s)) x) =
      vector U (act (wholePower (step hν) (step_norm hν) (count t s)) y) := by
  let A := wholePower (step hν) (step_norm hν) (count t s)
  rw [← sub_eq_zero,← map_sub,← norm_eq_zero]
  refine tendsto_nhds_unique (norm_vector U (act A x - act A y)) ?_
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_count ht hs] with i hi
  exact first_step (H := Whole ν) (A := step hν) (step_norm hν) (x.val i) (y.val i) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
