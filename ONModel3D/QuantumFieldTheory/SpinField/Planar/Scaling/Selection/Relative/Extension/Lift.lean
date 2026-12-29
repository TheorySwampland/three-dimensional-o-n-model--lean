module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Discrete

/-! A single family of auxiliary probes on the stationary jets
gives analytic coordinates for all the emitted real entries.
The force and its marker come from the original period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open Selection.Terminal Selection.Valuation Selection.Projection Selection.Letter
open MvPowerSeries BoundedContinuousFunction
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_constant scalar)
open UniqueCFT.Rigidity.Approx (convergent)

variable {ι α β : Type} {F : ι → MvPowerSeries ι ℝ}

private def realPart : Formal ι →ₗ[ℝ] Formal ι where
  toFun := realSeries
  map_add' := map_add _
  map_smul' c p := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_realSeries,RingHom.id_apply,LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower,coeff_realSeries]
    exact map_smul (Complex.ofRealCLM.comp Complex.reCLM) c (coeff d p)

theorem real_complex (p : MvPowerSeries ι ℝ) :
    realSeries (complexSeries ι p) = complexSeries ι p := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_realSeries]
  change ((coeff d (MvPowerSeries.map (algebraMap ℝ ℂ) p)).re : ℂ) = _
  rw [coeff_map]
  rfl

variable [Fintype ι] [DecidableEq ι]
    {Ω E : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z : E → α} {T : Observation ι α} {O : Observation ι β}
    {u : Ω → E} {P : Ω → MvPowerSeries ι ℝ}

theorem ContinuousReading.analytic
    (h : ContinuousReading (fun i => complexSeries ι (F i)) T z)
    (hj : Linear.JetReading (fun i => complexSeries ι (F i)) T)
    (ht : AnalyticProbe (fun i => complexSeries ι (F i)))
    (hs : T.AnalyticTrace (fun i => complexSeries ι (F i)))
    (hu : ∀ w, ‖u w‖ ≤ 1)
    (hp : ∀ w, Agrees (fun i => complexSeries ι (F i)) T (z (u w)) (complexSeries ι (P w))) :
    ∃ Z : (ι → ℝ) → Ω →ᵇ ℝ, AnalyticAt ℝ Z 0 ∧
      ∀ w, complexSeries ι (P w) - scalar (fun x => Z x w) ∈
        forceIdeal (fun i => complexSeries ι (F i)) := by
  obtain ⟨p,hc,ha⟩ := h.choose hj
  let r := realPart.comp p
  have hd (d) : Continuous fun x => coeff d (r x) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (hc d))
  have he (x) : ∃ q : convergent ι, r x - inclusion ι q ∈
      forceIdeal (fun i => complexSeries ι (F i)) := by
    obtain ⟨q,hq⟩ := (ha x).descent ht hs
    have hm := realSeries_mem_forceIdeal hq
    rw [map_sub] at hm
    exact ⟨⟨_,conv_realSeries q.property⟩,hm⟩
  have hr (w) : realSeries (r (u w)) = r (u w) := rfl
  obtain ⟨Z,hZ,hq⟩ := table hd he u hu hr
  refine ⟨Z,hZ,fun w => ?_⟩
  have hm := realSeries_mem_forceIdeal ((hp w).sub (ha (u w)))
  rw [map_sub,real_complex] at hm
  have hv := add_mem hm (hq w)
  change complexSeries ι (P w) - r (u w) +
    (r (u w) - scalar (fun x => Z x w)) ∈ _ at hv
  rwa [sub_add_sub_cancel] at hv

theorem ContinuousReading.period
    (h : ContinuousReading (fun i => complexSeries ι (F i)) T z)
    (hj : Linear.JetReading (fun i => complexSeries ι (F i)) T)
    (hO : Period.Discrete F O) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hg : Branch.Growth O) (hg' : Branch.Growth T)
    (hu : ∀ w, ‖u w‖ ≤ 1)
    (hp : ∀ w, Agrees (fun i => complexSeries ι (F i)) T (z (u w)) (complexSeries ι (P w))) :
    ∃ Z : (ι → ℝ) → Ω →ᵇ ℝ, AnalyticAt ℝ Z 0 ∧
      ∀ w, complexSeries ι (P w) - scalar (fun x => Z x w) ∈
        forceIdeal (fun i => complexSeries ι (F i)) := by
  have h₀ (i) : constantCoeff (complexSeries ι (F i)) = 0 := by
    rw [complexSeries_constant,hz,Complex.ofReal_zero]
  have hi := isolated hg (hO.marker hd) h₀ hO.reading.jets
  exact h.analytic hj (hO.probe hz hd hg) (trace hi hg' hj) hu hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
