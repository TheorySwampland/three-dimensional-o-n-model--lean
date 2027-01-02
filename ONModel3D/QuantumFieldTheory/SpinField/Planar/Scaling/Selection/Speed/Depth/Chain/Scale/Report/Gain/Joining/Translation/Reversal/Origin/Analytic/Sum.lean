module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Budget

/-! A uniform coefficient budget for a finite sum or a projected velocity column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {f g : ℝ → ℝ} {K L C B : ℝ}

variable {ι : Type} [Fintype ι]

theorem Budget.sum {u : ι → ℝ → ℝ} {A : ι → ℝ}
    (hK : 0 ≤ K) (h : ∀ i, Budget (u i) K (A i)) :
    Budget (fun t => ∑ i, u i t) K (∑ i, A i) := by
  have ha := Finset.analyticAt_fun_sum univ fun i _ => (h i).analytic
  refine ⟨ha,hK,sum_nonneg fun i _ => (h i).charge,fun n => ?_⟩
  have hx : Expands (fun t : ℝ => ∑ i, u i (0+t)) (fun j => ∑ i, Arc.coeff 0 (u i) j) := by
    filter_upwards [eventually_all.mpr fun i => Arc.expands (h i).analytic] with t ht
    simpa only [smul_sum] using hasSum_sum (s := univ) (fun i _ => ht i)
  rw [(Arc.expands ha).unique hx .rfl,mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => (h i).bound _)

theorem vector_rate {u : ℝ → ι → ℝ} (hu : AnalyticAt ℝ u 0) :
    ∃ K ≥ (1:ℝ), ∀ i, Budget (fun t => u t i) K K := by
  obtain ⟨K,hK,hb⟩ := ray_bound hu
  let L := fun i => (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  have hp := zero_le_one.trans hK
  refine ⟨K,hK,fun i => ⟨((L i).analyticAt _).comp hu,hp,hp,fun j => ?_⟩⟩
  rw [ray_eval (g := fun t => u t i) hu (L i) .rfl,← Real.norm_eq_abs]
  have he := hb j
  rw [add_comm,pow_succ] at he
  exact (norm_le_pi_norm (Arc.coeff 0 u j) i).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
