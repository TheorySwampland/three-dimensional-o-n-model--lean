module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The neutral and odd solves use a common inverse tolerance. The
radius of the neutral solution can be made smaller than any fixed
positive cap after the detector and site budget are known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual

open Reference Reference.Tuning
open Filter
open Reference.Intermediate (stop)
open scoped Topology Classical

open Real (exp)
variable {χ : Atlas.Resolution} {I : Type} [Fintype I]
    {a : Schedule} {P : Prefix a}
    {H C δ ε τ D r B K s e : ℝ} {k : ℕ}

structure Choice (O : Atlas.Instrument χ I) (P : Prefix a)
    (C K H s δ e : ℝ) : Prop where
  margin : Response.Margin C K a.r (a.ρ^2) s δ e
  small : s ≤ P.C
  start : P.C*s ≤ 1
  budget : s ≤ O.budget / H

theorem choice (O : Atlas.Instrument χ I) (P : Prefix a) (C : ℝ)
    (hK : 0 ≤ K) (hh : 0 < H) (hc : 2 ≤ P.C) (hr : 0 < r) :
    ∃ s δ e, s ≤ r ∧ Choice O P C K H s δ e := by
  have hp : 0 < P.C := by linarith
  let R := min a.r (min P.C (min P.C⁻¹ (min (O.budget/H) r)))
  have hR : 0 < R := lt_min P.radius (lt_min hp (lt_min (inv_pos.mpr hp)
    (lt_min (div_pos O.budget_pos hh) hr)))
  have hρ : 0 < a.ρ := Real.rpow_pos_of_pos (zero_lt_one.trans a.scale) _
  obtain ⟨s,δ,e,m⟩ := Response.margin C hK hR (pow_ne_zero 2 hρ.ne')
  obtain ⟨hs,hc,hi,hb,hr⟩ : s ≤ a.r ∧ s ≤ P.C ∧ s ≤ P.C⁻¹ ∧
      s ≤ O.budget / H ∧ s ≤ r := by
    simpa only [R,le_min_iff] using m.domain
  refine ⟨s,δ,e,hr,⟨{m with domain := hs},hc,?_,hb⟩⟩
  exact (mul_le_mul_of_nonneg_left hi hp.le).trans_eq (mul_inv_cancel₀ hp.ne')

theorem decay (B : ℝ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ ∧ τ ≤ Real.log 2 ∧ τ*B ≤ 1/8 := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hv := ht.mul_const B
  rw [zero_mul] at hv
  filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const (Real.log_pos
    (by norm_num : (1:ℝ) < 2)),hv.eventually_le_const (by norm_num : (0:ℝ) < 1/8)]
    with τ hτ hu hv
  exact ⟨hτ,hu,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
