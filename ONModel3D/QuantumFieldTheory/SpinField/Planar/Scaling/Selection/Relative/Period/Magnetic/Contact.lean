module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table

/-! Restrict the analytic magnetic table to detector arcs. The
coefficient compared at each finite cutoff is the prescribed formal
coefficient even when the force first appears at the next order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Filter Module Residue Residue.Fixed
open UniqueCFT.Rigidity.Arc (scalar)
open scoped Topology

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {X σ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : Basis ι ℝ X)
    {F : ι → MvPowerSeries ι ℂ} {P : Ω → MvPowerSeries ι ℂ}
    {Z : (ι → ℝ) → Network.Table.Map Ω} {a : Terminal.Arc ι}
    {γ : ℝ → X} {v : FormalMultilinearSeries ℝ ℝ X} {t : ℕ → Network.Table.Map Ω}
    {M : ℕ → ℕ → Depth.Sample ι σ (Network.Table.Map Ω)}
    {cut : ℕ → Network.Table.Map Ω →L[ℝ] Network.Table.Map Ω}

theorem entry_coeff (hZ : AnalyticAt ℝ Z 0)
    (hI : ∀ x, P x - scalar (fun y => Z y x) ∈ forceIdeal F)
    (hγ : HasFPowerSeriesAt γ v 0) (h₀ : γ 0 = 0) (ha : IsLocalHom a)
    (hv : Represents a (chart b v)) (ht : Expands ((Z ∘ b.equivFunL) ∘ γ) t)
    {k : ℕ} (hk : ∀ i, ∀ j ≤ k, PowerSeries.coeff j (a (F i)) = 0) (x : Ω) :
    PowerSeries.coeff k (a (P x)) = (t k x : ℂ) := by
  have hz : AnalyticAt ℝ (fun y => Z y x) 0 := ((Network.Table.eval x).analyticAt _).comp hZ
  obtain ⟨w,hw⟩ := hz
  have hw' : HasFPowerSeriesAt (fun y => Z y x) w ((b.equivFunL ∘ γ) 0) := by
    rwa [Function.comp_apply,h₀,map_zero]
  have hW := (Restriction.expands_coeff (hw'.comp (chart_series b hγ))).unique
    (ht.map (Network.Table.eval x)) .rfl
  have he := Extension.same_iff.mp (hI x) a ha k hk
  rw [scalar_coeff ha hv (chart_zero b hγ h₀) hw,hW] at he
  exact he

/-- On every real detector arc the formal coefficient is itself a
bounded measurable table. Its norm and measurability come from the lift. -/
theorem coefficient_table (hZ : AnalyticAt ℝ Z 0)
    (hI : ∀ x, P x - scalar (fun y => Z y x) ∈ forceIdeal F)
    (hγ : HasFPowerSeriesAt γ v 0) (h₀ : γ 0 = 0) (ha : IsLocalHom a)
    (hv : Represents a (chart b v))
    {k : ℕ} (hk : ∀ i, ∀ j ≤ k, PowerSeries.coeff j (a (F i)) = 0) :
    ∃ u : Network.Table.Map Ω, ∀ x, PowerSeries.coeff k (a (P x)) = (u x : ℂ) := by
  have hz : (b.equivFunL ∘ γ) 0 = 0 := by rw [Function.comp_apply,h₀,map_zero]
  obtain ⟨u,hu⟩ := expands_of_analytic (hZ.comp_of_eq (chart_series b hγ).analyticAt hz)
  exact ⟨u k,entry_coeff b hZ hI hγ h₀ ha hv hu hk⟩

theorem calibrates (hZ : AnalyticAt ℝ Z 0)
    (hI : ∀ x, P x - scalar (fun y => Z y x) ∈ forceIdeal F)
    (h : ∀ (a : Terminal.Arc ι), IsLocalHom a → ∀ v, Represents a (chart b v) → ∀ k,
      (∀ i, ∀ j ≤ k, PowerSeries.coeff j (a (F i)) = 0) →
      ∀ u : Network.Table.Map Ω, (∀ x, PowerSeries.coeff k (a (P x)) = (u x : ℂ)) →
      ∀ A, Depth.Calibrated k (fun j => (M A j).read a (M A j).laws k) (cut A u)) :
    Depth.Calibrates b F M (Z ∘ b.equivFunL) (ContinuousLinearMap.id ℝ _) cut := by
  intro γ v hγ h₀ a ha hv t ht k hk
  exact h a ha v hv k hk (t k) (entry_coeff b hZ hI hγ h₀ ha hv ht hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
