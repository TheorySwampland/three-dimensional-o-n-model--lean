module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Contact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Field
import Mathlib.Analysis.Analytic.Linear

/-! After calibration has already been carried out in the full
table norm, no additional leg factors are needed. Use the analytic
identity in the space of measurable tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Filter Residue Selection.Path
open scoped Topology ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

private def termAt (k : ℕ) (x : Network.Table.Map Ω) :
    FormalMultilinearSeries ℝ ℝ (Network.Table.Map Ω) :=
  fun n => if n = k then ContinuousMultilinearMap.mkPiRing ℝ (Fin n) x else 0

private theorem termAt_coeff (k : ℕ) (x : Network.Table.Map Ω) (n : ℕ) :
    (termAt k x).coeff n = if n = k then x else 0 := by
  by_cases h : n = k <;> simp [termAt,FormalMultilinearSeries.coeff,h]

private theorem read_term (k : ℕ) (x a : Network.Table.Map Ω) :
    (substitute ((ContinuousLinearMap.id ℝ _).fpowerSeries a) a (termAt k x)).coeff k = x := by
  let q := termAt k x
  have hq : HasFPowerSeriesAt q.sum q 0 :=
    (q.hasFiniteFPowerSeriesOnBall_of_finite (n := k+1)
      (fun n h => ite_eq_right (show n ≠ k by omega))).hasFPowerSeriesAt
  have h := ((ContinuousLinearMap.id ℝ _).hasFPowerSeriesOnBall a).changeOrigin
    (y := origin q - a) ENNReal.coe_lt_top
  have he : origin q = q.sum 0 := hq.coeff_zero _
  rw [add_sub_cancel] at h
  have hh := h.hasFPowerSeriesAt
  conv_rhs at hh => rw [he]
  have hu := (Restriction.expands_coeff (hh.comp hq)).unique (Restriction.expands_coeff hq) .rfl
  rw [substitute,Restriction.centered_eq,FormalMultilinearSeries.comp_removeZero]
  exact (congrFun hu k).trans ((termAt_coeff k x k).trans (ite_eq_left rfl))

/-- For a whole bounded table, norm convergence suffices for the
coefficient comparison at any fixed order. -/
theorem calibrated_of_limit {u : ℕ → Network.Table.Map Ω} {x : Network.Table.Map Ω}
    (k : ℕ) (hu : Tendsto u atTop (𝓝 x)) : Depth.Calibrated k u x := by
  let a := origin (termAt k x)
  let p := (ContinuousLinearMap.id ℝ _).fpowerSeries a
  have hp : 0 < p.radius := by simp [p]
  have hN : Depth.Norming (Network.Table.eval (Ω := Ω)) 1 := by
    refine ⟨one_pos,Network.Table.eval_contract,fun y d hd hy => ?_⟩
    rw [one_mul]
    exact (Network.Table.norm_le hd.le).mpr hy
  refine ⟨Network.Table.Map Ω,Ω,inferInstance,inferInstance,Network.Table.eval,1,0,
    (fun i => Fin.elim0 i),termAt k ∘ u,termAt k x,p,hN,hp,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,?_,Eventually.of_forall fun j => (read_term k (u j) a).symm,
    (read_term k x a).symm⟩
  intro n _
  simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul,Depth.signal,PowerSeries.coeff_mk,
    Function.comp_apply,termAt_coeff]
  by_cases hn : n = k
  · simp only [ite_eq_left hn,Network.Table.eval_apply]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_fst.eventually (Metric.tendsto_nhds.mp hu ε hε)] with z hz
    rw [dist_zero_right]
    exact (Network.Table.norm_eval_le (u z.1 - x) z.2).trans_lt
      (by rwa [← dist_eq_norm])
  · simp only [ite_eq_right hn,sub_self]
    exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
