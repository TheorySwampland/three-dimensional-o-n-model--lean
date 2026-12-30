module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Subsequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cut

/-! Transfer a lattice approximation with its order of cutoff
removal to a limit at moving time and curvature. No regularity in
the limiting curvature is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

open Peak.Curvature (response)

/-- The angular variables are compared at the limiting geometry.
First send the lattice spacing to zero, then smooth less at the
antipode, and finally shrink the excised cap about the insertion. -/
def Approximates (u : Ultrafilter ℕ) (q : ℕ → ℝ → ℝ → ℝ) (F : PairField) (d : ℝ) : Prop :=
  ∀ z ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] z) → ∀ δ > 0,
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ i in u,
      dist (q i (y i).1 (y i).2) (cutExchange F d z.2 ρ ε) < δ

theorem Approximates.moving {u : Ultrafilter ℕ} {q : ℕ → ℝ → ℝ → ℝ}
    {F : PairField} {D : ℝ → Point 2 → ℝ} {d U : ℝ}
    (h : Approximates u q F d) (hr : Reflects F d)
    (hp : SphericalPair (constantKernel F) D d U) :
    Moving u q (response (sourceIntegral U (constantKernel F)) d) := by
  intro z hz y hy
  let l := 𝓝[>] (0 : ℝ)
  have ht : Tendsto (fun p : ℝ × ℝ => cutExchange F d z.2 p.2 p.1) (l ×ˢ l)
      (𝓝 (response (sourceIntegral U (constantKernel F)) d z.2)) :=
    hr.cutExchange_limit hp hz.2 tendsto_snd tendsto_fst
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨A, ha, B, hb, hv⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp ht _ (half_pos hδ))
  obtain ⟨ε, hε, h₁⟩ := (ha.and (h z hz y hy _ (half_pos hδ))).exists
  obtain ⟨ρ, hρ, h₂⟩ := (hb.and h₁).exists
  filter_upwards [h₂] with i hi
  exact (dist_triangle _ (cutExchange F d z.2 ρ ε) _).trans_lt
    ((add_lt_add hi (hv hε hρ)).trans_eq (add_halves δ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
