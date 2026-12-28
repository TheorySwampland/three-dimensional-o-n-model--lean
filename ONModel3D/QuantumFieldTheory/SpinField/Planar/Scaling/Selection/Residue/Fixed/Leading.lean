module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Limit

/-! Transfer to the analytic replacement at its first nonzero order.
The moving drift only has to converge coefficientwise in the scalar
letter chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open Filter Module PowerSeries Restriction IsLocalRing UniqueCFT.Rigidity.Arc
open scoped Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {σ X V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l : Filter σ} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
  {Z : X → V} {raw : σ → FormalMultilinearSeries ℝ X V}
  {u : σ → FormalMultilinearSeries ℝ X X} {h : κ → MvPowerSeries ι ℂ} {f : X → X}

theorem Converges.real [l.NeBot] (h : Converges l b F u) (i : ι) (d : ι →₀ ℕ) :
    (MvPowerSeries.coeff d (F i)).im = 0 := by
  have ht := (Complex.continuous_im.tendsto _).comp (h i d)
  simp only [Function.comp_def, force_real] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem Converges.flat (h : Converges l b F u)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (x : X) (k : ℕ) (hk : k ≤ 1) :
    Tendsto (fun s => u s k (fun _ => x)) l (𝓝 0) := by
  obtain ⟨v, hv, hv'⟩ := straight x
  obtain ⟨a, ha, hr⟩ := exists_arc (chart_zero b hv (zero_smul _ _))
  have ht := h.along ha hr hv (zero_smul _ _) k (x := 0) (fun i => by
    rw [two ha hz hd i k (Nat.lt_succ_of_le hk), map_zero, Finsupp.zero_apply, Complex.ofReal_zero])
  refine ht.congr fun s => ?_
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact (u s).comp_coeff_zero v _ _
  rw [pull, FormalMultilinearSeries.coeff, FormalMultilinearSeries.comp_coeff_one]
  exact congrArg (u s 1) (funext fun _ => hv')

theorem Converges.limits (hF : Converges l b F u) (hT : Stationary l b F Z raw)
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
  exact ⟨fun k hk => hF.along ha hr hv hv₀ k (fun i => (hc i k hk).trans (he i k)),
    hT c v hv hv₀ a ha hr m (fun i k hk => (hc i k hk.le).trans (hz i k hk))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
