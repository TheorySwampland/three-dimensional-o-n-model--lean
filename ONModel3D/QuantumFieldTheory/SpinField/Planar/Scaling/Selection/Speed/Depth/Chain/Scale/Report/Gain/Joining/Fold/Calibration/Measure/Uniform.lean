module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Disk
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Fix a radius before choosing a direction, a translated support or a reduced price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Filter Real
open Acceleration.Register (Geometry)
open scoped Topology

variable {A : Type} [MeasurableSpace A]
    {m D₀ : ℕ} {H r u δ C D κ ρ ρ₀ : ℝ}

theorem uniform_cost (geo : Geometry m H r u δ)
    (hC : 0 < C) (hD : 0 < D) (hκ : 0 < κ) (hq : 0 < D₀)
    (hr : 0 < ρ) (hr' : 0 < ρ₀) (K b L R : ℝ) (d : ℕ) (hR : 0 < R) :
    ∃ ε > (0:ℝ), ε ≤ ρ ∧ ε ≤ ρ₀ ∧ K*ε ≤ Real.log (3/2) ∧
      CanPrepare A m H C D κ D₀ ε ∧
      (∀ s : ℝ, 0 < s → s ≤ ε →
        exp (4*b*s*d) ≤ 2 ∧ exp (2*b*s) ≤ 3/2 ∧ L*s ≤ 1/2) ∧
      ∀ᶠ t : ℝ in 𝓝 0, |t| < ε ∧ |t| < ε/2/2 ∧ 2*(K*|t|) ≤ R := by
  have hp : ∀ᶠ ε : ℝ in 𝓝 0, K*ε < Real.log (3/2) :=
    (show ContinuousAt (fun ε : ℝ => K*ε) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using Real.log_pos (show (1:ℝ) < 3/2 by norm_num)))
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min ρ ρ₀ :=
    (show ∀ᶠ ε : ℝ in 𝓝 0, ε < min ρ ρ₀ from gt_mem_nhds (lt_min hr hr')).filter_mono
      nhdsWithin_le_nhds
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,h₀,h₁,h₂,h₃⟩ := (hh.and
    (he.and ((hp.filter_mono nhdsWithin_le_nhds).and
      ((finite_preparation (A := A) geo hC hD hκ hq).and (terminal_disk b L d))))).exists
  obtain ⟨ha,hb⟩ := lt_min_iff.mp h₀
  refine ⟨ε,hε,ha.le,hb.le,h₁.le,h₂,h₃,?_⟩
  have hu : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε/2/2 :=
    (show ContinuousAt (fun t : ℝ => |t|) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using half_pos (half_pos hε)))
  have hv : ∀ᶠ t : ℝ in 𝓝 0, 2*(K*|t|) < R :=
    (show ContinuousAt (fun t : ℝ => 2*(K*|t|)) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hR))
  filter_upwards [hu,hv] with t ht ht'
  exact ⟨ht.trans ((half_lt_self (half_pos hε)).trans (half_lt_self hε)),ht,ht'.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
