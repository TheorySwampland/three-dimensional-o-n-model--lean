module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Corrector

/-! Recover the analytic field with all its period factors from
the coordinate identities. This requires no integration in the
space of bounded tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {V G U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {θ : ℝ} {M : G →L[ℝ] G}

variable {o : V} {L : V →L[ℝ] U} {B : V → G →L[ℝ] G}
    {A D : V → G →L[ℝ] U} {W : V → Corrections G →L[ℝ] G →L[ℝ] V}
    {Ω : Type*} {test : Ω → U →L[ℝ] ℝ}

variable [CompleteSpace G]

theorem PeriodRows.balance (h : PeriodRows θ o L test B A D W)
    (hB : AnalyticAt ℝ B o) (h₀ : B o = 0) :
    ∀ᶠ v in 𝓝 o, D v + (L.comp (corrector θ B W v)).comp (B v) = A v := by
  have ht : Tendsto B (𝓝 o) (𝓝 0) := h₀ ▸ hB.continuousAt.tendsto
  filter_upwards [h.rows,ht.eventually (recover_near G h.small)] with v hv hq
  refine ContinuousLinearMap.ext fun x => h.separates _ _ fun i => ?_
  obtain ⟨Y,hY,hD,hW⟩ := hv i
  have he := coordinate_sum (Y := Y) (n := id)
    (C := fun q => (test i).comp (L.comp (W v q))) hq.1 hq.2 hY hD hW
  have hx := congrArg (fun P : G →L[ℝ] ℝ => P x) he
  simpa only [corrector,ContinuousLinearMap.comp_apply,_root_.add_apply,
    _root_.neg_apply,map_add,map_neg] using hx

theorem PeriodRows.analytic_full (h : PeriodRows θ o L test B A D W)
    (hB : AnalyticAt ℝ B o) (h₀ : B o = 0) (hA : AnalyticAt ℝ A o) :
    AnalyticAt ℝ D o := by
  have hc := corrector_analytic h.small hB h₀ h.analytic
  have ha : AnalyticAt ℝ (fun v => A v - (L.comp (corrector θ B W v)).comp (B v)) o :=
    hA.sub (Chart.analytic_comp (Chart.analytic_comp analyticAt_const hc) hB)
  exact ha.congr ((h.balance hB h₀).mono fun _ hh => (eq_sub_of_add_eq hh).symm)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
