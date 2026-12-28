module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Stationary

/-! The fixed-position force and undifferentiated raw table suffice for
the real arc input to the residue calculation. The analytic replacement
is only used after the finite stationary order has been identified. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open Filter Module PowerSeries Restriction IsLocalRing UniqueCFT.Rigidity.Arc
open scoped Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {σ X V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l : Filter σ} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
  {Z : X → V} {raw : σ → FormalMultilinearSeries ℝ X V}
  {p : FormalMultilinearSeries ℝ X X} {u : σ → FormalMultilinearSeries ℝ X X}
  {h : κ → MvPowerSeries ι ℂ} {f : X → X}

theorem Encodes.limits (hF : Encodes b F p)
    (hu : ∀ k, Tendsto (fun s => u s k) l (𝓝 (p k))) (hT : Stationary l b F Z raw)
    (hf : AnalyticAt ℝ f 0) (hint : ∀ j, Dependent F (h j))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range h)) :
    Limits l Z f raw u := by
  intro c v hv hv₀ d hd m hm _
  obtain ⟨a, ha, hr⟩ := exists_arc (chart_zero b hv hv₀)
  have he := residual_coeff b ha hr hv hv₀ hf hd
  have hz (i : ι) (k : ℕ) (hk : k < m) : coeff k (a (scalar (residual b f i))) = 0 := by
    rw [he, hm _ hk, map_zero, Finsupp.zero_apply, Complex.ofReal_zero]
  have hc := replacement ha hint hmod hz
  refine ⟨?_, hT c v hv hv₀ a ha hr m (fun i k hk => (hc i k hk.le).trans (hz i k hk))⟩
  intro k hk
  have h₁ : (p.comp v).coeff k = d k := by
    apply b.repr.injective
    ext i
    apply Complex.ofReal_injective
    rw [← hF.along b ha hr hv hv₀, ← he]
    exact hc i k hk
  rw [← h₁]
  exact continuous_comp (fun i _ => hu i) (fun _ _ => tendsto_const_nhds)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
