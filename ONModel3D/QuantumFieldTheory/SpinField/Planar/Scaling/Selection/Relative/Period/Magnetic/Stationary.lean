module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Calibration

/-! At fixed graph size the coefficient comparison only asks for
uniform convergence on the labels. The sampled levels then give the
stationary test of the analytic magnetic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Filter Module Residue Meet Meet.Weight
open UniqueCFT.Rigidity.Arc (scalar)
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω]

theorem uniform_limit {u : ℕ → Network.Table.Map Ω} {x : Network.Table.Map Ω}
    (hu : Tendsto (fun t : ℕ × Ω => u t.1 t.2 - x t.2) (atTop ×ˢ ⊤) (𝓝 0)) :
    Tendsto u atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_,hs,_,ht,h⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp hu (ε/2) (half_pos hε))
  filter_upwards [hs] with j hj
  rw [dist_eq_norm]
  refine ((Network.Table.norm_le (half_pos hε).le).mpr fun t => ?_).trans_lt (half_lt_self hε)
  have he := h hj (eventually_top.mp ht t)
  rw [dist_zero_right] at he
  exact he.le

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {X σ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : Basis ι ℝ X)
    {F : ι → MvPowerSeries ι ℂ} {P : Ω → MvPowerSeries ι ℂ}
    {Z : (ι → ℝ) → Network.Table.Map Ω}
    {M : ℕ → ℕ → Depth.Sample ι σ (Network.Table.Map Ω)}
    {S : Space Ω (Network.Table.Map Ω) ℝ} {l : Filter σ} [l.IsCountablyGenerated] [l.NeBot]
    {A w : σ → ℝ} {N : σ → ℕ} {raw : σ → FormalMultilinearSeries ℝ X (Network.Table.Map Ω)}
    {layer : σ → ℕ → FormalMultilinearSeries ℝ X (Network.Table.Map Ω)}

theorem fixed_of_levels (hF : Depth.Flat F) (hZ : AnalyticAt ℝ Z 0)
    (hI : ∀ x, P x - scalar (fun y => Z y x) ∈ forceIdeal F)
    (hw : PositiveScale l w) (hr : Room l w A N)
    (he : ∀ i, Level l (S.degree X i) A N (fun s => raw s i) (fun s j => layer s j i))
    (hobs : ∀ D j, (M D j).Observed l F j) (hop : Depth.Opening l b M N S layer)
    (h : ∀ a : Terminal.Arc ι, IsLocalHom a → ∀ v, Fixed.Represents a (Fixed.chart b v) →
      ∀ k, (∀ i, ∀ j ≤ k, PowerSeries.coeff j (a (F i)) = 0) →
      ∀ u : Network.Table.Map Ω, (∀ x, PowerSeries.coeff k (a (P x)) = (u x : ℂ)) →
      ∀ D, Tendsto (fun j => (M D j).read a (M D j).laws k) atTop (𝓝 (S.mask D u))) :
    Fixed.Stationary l b F (Z ∘ b.equivFunL) raw := by
  have hz : AnalyticAt ℝ (Z ∘ b.equivFunL) 0 :=
    hZ.comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)
  exact Depth.stationary_of_levels hF hz hw hr he hobs hop
    (calibrates b hZ hI fun a ha v hv k hk u hu D =>
      calibrated_of_limit k (h a ha v hv k hk u hu D))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
