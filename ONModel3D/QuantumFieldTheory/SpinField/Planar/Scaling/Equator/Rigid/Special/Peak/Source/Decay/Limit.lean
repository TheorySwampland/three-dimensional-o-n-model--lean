module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Lattice

/-! Along the fixed filter the density-divided words converge
locally uniformly off the collision planes. The finite law
controls both collisions and the end at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal
open Critical Stress.Fixed
open Mixed (Symbol Table)
open Equator.Quiet.Profile.Insertion (Frame)

variable {m : ℕ} {δ M B C D β : ℝ} {F : ℕ → Frame}
    {X : ℕ → Observable} {z : ℕ → Fin m → Site} {y : Config 2 m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ}

theorem closed (hu : (u : Filter ℕ) ≤ atTop) (hz : Tendsto (centers F z) u (𝓝 y))
    (he : ∀ᶠ i in u, Hollow δ M (centers F z i) (g i)) (hg : tracks u g f) :
    Hollow δ M y f := by
  obtain ⟨i,hi⟩ := he.exists
  have ha := tendsto_pi_nhds.mp hz
  have hb (x : Point 2) : Tendsto (fun i => g i x) u (𝓝 (f x)) :=
    hg _ _ tendsto_const_nhds
  refine ⟨hi.size,hi.positive,fun j k hjk => ?_,fun j x hx => ?_,
    (hg.continuous hu).measurable,fun x => ?_⟩
  · exact ge_of_tendsto ((ha j).dist (ha k)) (he.mono fun _ hi => hi.fixed hjk)
  · refine ge_of_tendsto ((ha j).dist tendsto_const_nhds) ?_
    filter_upwards [he,(hb x).eventually (eventually_ne_nhds hx)] with i hi h'
    exact hi.away j _ h'
  exact le_of_tendsto (hb x).abs (he.mono fun _ hi => hi.bound x)

variable (A : Table u ν (time F) X) (v : Fin m → Symbol)
    (h : Setup u F ν X) (hz : Tendsto (centers F z) u (𝓝 y))
    (he : ∀ᶠ i in u, Hollow δ M (centers F z i) (g i)) (hg : tracks u g f)

include h hz he hg

theorem moment_limit (hb : β ∈ Ioo (1/2:ℝ) (3/4)) (hB : 0 < B) (hD : 0 < D)
    (ht : ∀ᶠ i in u, Tariff (F i) (X i) δ C B D β) (n : ℕ) :
    Tendsto (fun i => term (F i) (X i) v (z i) (g i) n) u (𝓝 (coefficient A v y f n)) := by
  have hf := closed h.large hz he hg
  rw [coefficient_eq A v]
  have hj := joint A v h.state h.top hz (ratio_tracks hg) n
  refine Tendsto.div_const (converge h.large (clear_open y n).measurableSet
    ((points_ac n).ae_le (clear_full hf.injective n)) hj ?_
    ((packet_second A v hf n).mono (le_max_right
      (second β (B^m * amountPerLeg D β δ M ^ n) n) _))) _
  filter_upwards [he,ht] with i hi hi'
  exact (discrete_second v hi' hi hB hD hb n).mono (le_max_left ..)

theorem tilt_limit :
    Tendsto (fun i => ∑' n, term (F i) (X i) v (z i) (g i) n) u (𝓝 (value A v y f)) := by
  obtain ⟨C,B,hB,D,hD,β,hb,ht⟩ := eventualTariff h.free h.state h.top h.smooth h.price
    (closed h.large hz he hg).size
  refine tendsto_tsum_of_dominated_convergence
    (summable (B^m) (amountPerLeg D β δ M) β)
    (moment_limit A v h hz he hg hb hB hD ht) ?_
  filter_upwards [he,ht] with i hi hi'
  exact term_bound v hi' hi hB hD hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
