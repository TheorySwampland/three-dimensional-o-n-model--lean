module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! Separated real-component limits of every fixed order in the
heated state. A fixed smooth bump approximates the moving point
observation. Its limiting mean is determined by the one given field
law and uses no full-mesh convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Stress (position)
open FirstZero.Ball (RealWord)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2}
    {a : ℕ → Spacing} {β : ℕ → ℝ} {n : ℕ} {x : ℕ → Fin n → Site} {y : Config 2 n}

/-- The canonical point reading in the one chosen law. -/
def limit (P : FieldLaw 2) (l : Fin n → Fin 2) (y : Config 2 n) : ℝ :=
  limUnder atTop (fun j => RealWord P l (Rotation.probes y j))

theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : ∀ᶠ k in atTop, β k ∈ Set.Ioc 0 betaChi) (ha : Vanishing a)
    (l : Fin n → Fin 2) (hi : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ u : Fin n → Site,
      (∀ i, dist (position (a k) (u i)) (y i) ≤ δ) →
      |(probeUnit ν S p (a k)).val ^ n * spinMoment (XY.freeState (β k)) l u -
        (probeUnit ν S p (a k)).val ^ n * spinMoment (XY.freeState (β k)) l (x k)| ≤ ε := by
  by_contra! hbad
  let b (j : ℕ) := 1 / (j + 1 : ℝ)
  have ht : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm (j : ℕ) : ∃ k ≥ j, ∃ u : Fin n → Site,
      (∀ i, dist (position (a k) (u i)) (y i) ≤ b j) ∧
      ε < |(probeUnit ν S p (a k)).val ^ n * spinMoment (XY.freeState (β k)) l u -
        (probeUnit ν S p (a k)).val ^ n * spinMoment (XY.freeState (β k)) l (x k)| := by
    obtain ⟨k, h, hk⟩ := ((hbad (b j) (by unfold b; positivity)).and_eventually
      (eventually_ge_atTop j)).exists
    exact ⟨k, hk, h⟩
  choose k hk u hu he using hm
  have hk' := tendsto_atTop_mono hk tendsto_id
  have hnear : Tendsto (fun j => position (a (k j)) ∘ u j) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => hu j i) ht)
  have hd := rigid (a := a ∘ k) (β := β ∘ k) (x' := x ∘ k) hν hS hp (hk'.eventually hb)
    l hi (ha.comp hk') hnear (hx.comp hk')
  obtain ⟨j,hj⟩ := (hd.abs.eventually_le_const (by rwa [abs_zero] : |(0:ℝ)| < ε)).exists
  exact (he j).not_ge hj

/-- Every sequence of representatives converging to this configuration
has the same limit, with the field normalization of the critical row. -/
theorem moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : ∀ᶠ k in atTop, β k ∈ Set.Ioc 0 betaChi) (ha : Vanishing a)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (l : Fin n → Fin 2) (hi : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => (probeUnit ν S p (a k)).val ^ n * spinMoment (XY.freeState (β k)) l (x k))
      atTop (𝓝 (limit P l y)) := by
  let f (k : ℕ) := (probeUnit ν S p (a k)).val ^ n * spinMoment (XY.freeState (β k)) l (x k)
  let g (j : ℕ) := RealWord P l (Rotation.probes y j)
  have he {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ᶠ k in atTop, dist (f k) (g j) < ε := by
    obtain ⟨δ,hδ,hu⟩ := near hν hS hp hb ha l hi hx (half_pos hε)
    filter_upwards [Rotation.radius_tendsto.eventually_le_const hδ] with j hj
    exact Equator.Magnetic.close_window (ρ := fun k => XY.freeState (β k)) hS ha h l
      (fun i => (Rotation.probes_bump y j i).mono hj) hε f hu
  have hf : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨j,hj⟩ := (he (half_pos hε)).exists
    obtain ⟨N,hN⟩ := eventually_atTop.mp hj
    exact ⟨N, fun m hm k hk => (dist_triangle_right _ _ (g j)).trans_lt
      ((add_lt_add (hN m hm) (hN k hk)).trans_eq (add_halves ε))⟩
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hf
  have hg : Tendsto g atTop (𝓝 w) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [he (half_pos hε)] with j hj
    obtain ⟨k,hk,hk'⟩ := (hj.and (Metric.tendsto_nhds.mp hw _ (half_pos hε))).exists
    rw [dist_comm] at hk
    exact (dist_triangle _ (f k) _).trans_lt ((add_lt_add hk hk').trans_eq (add_halves ε))
  change Tendsto f atTop (𝓝 (limUnder atTop g))
  rwa [hg.limUnder_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
