module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Sampled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from canonical table readings to arbitrary rounding via a disjoint auxiliary scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Filter MeasureTheory Metric
open QFTInfra.Foundation (Point)
open Critical NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table Inner)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball seed_compare)
open Gap (pairing)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X Y : Traction.Remote.Box u g.a} {y : Point 2} {Λ : Table →ₗ[ℝ] ℝ}

theorem vary (K : Column g) {τ : ℕ → Observable} (hτ : ∀ᶠ n in u, IsBoundedObservable (τ n))
    {B : ℝ} {hB : 0 ≤ B} (hΛ : Traction.Remote.Samples hν (g.mesh g.follows_cell hB) τ u Λ)
    (h : Controlled g τ y) {π : ℕ → Point 2 → Site} (hπ : g.Follows π)
    (i j : Fin 3) {a : ℝ}
    (ha : Tendsto (fun e => Λ (place y (Traction.scaled K.Δ e (K.table i j)))) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun p : ℝ × ℕ => value g τ π (place y (Traction.scaled K.Δ p.1 (K.table i j))) p.2)
      ((𝓝[>] 0).curry (u : Filter ℕ)) (𝓝 a) := by
  obtain ⟨r,hr,D,hD,hc⟩ := h
  let Z := fun e => Traction.scaled K.Δ e (K.table i j)
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  let δ := (ε/8)/D
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨b,hb,hb'⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Set.Ioo 0 (r/2) from
    Ioo_mem_nhdsGT (half_pos hr)).and (seed_compare K.templates g.raw g.probe g.cluster hr hδ)).exists
  have hZ {e : ℝ} (he : e ∈ Set.Ioc 0 b) : Z e ∈ Clean (ball 0 r) :=
    scaled_ball K.templates i j he.1 (by linarith only [he.2,hb.2])
  filter_upwards [Ioc_mem_nhdsGT hb.1] with e he
  obtain ⟨v,hv,hd,χ,hχ,heq,hvq⟩ := ((show ∀ᶠ v : ℝ in 𝓝[>] 0, v ∈ Set.Ioc 0 b from
    Ioc_mem_nhdsGT hb.1).and ((Metric.tendsto_nhds.mp ha _ (half_pos hε)).and
      (separate (τ := τ) K hπ i j y he.1))).exists
  have hsmall : Priced hν g.F g.p g.Q (Z e - Z v) r δ :=
    hb' e v he.1 he.2 hv.1 hv.2 (.inr (i,j))
  have hh := hc hχ (Submodule.sub_mem _ (hZ he) (hZ hv)) hsmall δ hδ
  rw [map_sub] at hh
  have hl := canonical hΛ (place y (Z v))
    (hc g.follows_cell (hZ hv)
      (K.templates.price i j v hv.1 r (by linarith only [hv.2,hb.2])) 1 one_pos)
  filter_upwards [hh,value_sub g hτ χ (place y (Z e)) (place y (Z v)),
    Metric.tendsto_nhds.mp hl _ (by positivity : 0 < ε/4)] with n hn hn' hl'
  change |value g τ χ (place y (Z e) - place y (Z v)) n| ≤ _ at hn
  rw [hn',heq,hvq,← Real.dist_eq] at hn
  have hde : D*(δ+δ) = ε/4 := by unfold δ; field_simp; ring
  rw [hde] at hn
  refine lt_of_le_of_lt (dist_triangle _ (value g τ g.cell (place y (Z v)) n) _) ?_
  have hs := dist_triangle (value g τ g.cell (place y (Z v)) n) (Λ (place y (Z v))) a
  exact lt_of_le_of_lt (add_le_add hn hs)
    (by linarith only [hl',show dist (Λ (place y (Z v))) a < ε/2 from hd])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
