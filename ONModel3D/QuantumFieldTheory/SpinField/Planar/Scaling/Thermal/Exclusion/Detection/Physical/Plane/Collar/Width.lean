module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar.Layer
import Mathlib.Topology.Order.Monotone
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Choose a common width for all remote observations. The outer
radii are rational, and each interior information profile has at
most countably many discontinuities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory StatisticalMechanics Critical NonGaussian Metric QFTInfra.Foundation
open Equator.Window.Ramp.Channel (State)
open Stress.Fixed.Construction.Displacement.Report.Layer (cmi)
open scoped Topology

variable {ν : State} {K : Set (Point 2)} (hK : IsCompact K)
    {a : ℕ → Spacing} {U : Ultrafilter ℕ} {s v : ℝ}

def info (ν : State) (v s : ℝ) (b : Spacing) := cmi ν ∅ (frame hK v b) (band hK s b)

def Stable (ν : State) (a : ℕ → Spacing) (l : Filter ℕ) (s : ℝ) : Prop :=
  ∀ v : ℚ, s < v → ∀ ε > (0:ℝ), ∃ t < s,
    ∀ᶠ i in l, info hK ν v s (a i) ≤ info hK ν v t (a i) + ε

private theorem converges (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : s < v) :
    ∃ r, Tendsto (fun i => info hK ν v s (a i)) (U : Filter ℕ) (𝓝 r) := by
  obtain ⟨M,n,hn,hg⟩ := scale hK ha hs
  obtain ⟨C,hC⟩ := price hν M
  have hm : Set.Icc (0:ℝ) C ∈ U.map (fun i => info hK ν v s (a i)) := by
    refine Ultrafilter.mem_map.mpr (Eventually.filter_mono hu ?_)
    filter_upwards [hg,hn.eventually hC] with i hi hc
    exact ⟨price_nonneg hν (frame_disjoint hK _ hs.le),hc _ _ hi.2.2.1 fun x hx =>
      (frame_disjoint hK _ le_rfl).mono_right (hi.2.2.2 x hx)⟩
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨r,hr⟩

private theorem regular (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hu : (U : Filter ℕ) ≤ atTop) (r v : ℝ) :
    ∀ᵐ s : ℝ, s < r → r < v → ∀ ε > (0:ℝ), ∃ t < s,
      ∀ᶠ i in (U : Filter ℕ), info hK ν v s (a i) ≤ info hK ν v t (a i) + ε := by
  by_cases h : r < v
  · choose g hg using fun t : ℝ => converges hK hν ha hu ((min_le_right t r).trans_lt h)
    have hm : Monotone g := by
      intro x y hxy
      refine le_of_tendsto_of_tendsto (hg x) (hg y) (.of_forall fun i => ?_)
      exact price_mono hν (band_mono hK (a i) (min_le_min_right _ hxy))
        (frame_disjoint hK _ ((min_le_right y r).trans h.le))
    have hc : ∀ᵐ s : ℝ, ContinuousAt g s :=
      ae_iff.mpr (hm.countable_not_continuousAt.measure_zero volume)
    filter_upwards [hc] with s he hs _ ε hε
    have ht : Tendsto g (𝓝[<] s) (𝓝 (g s)) := he.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually_const_lt (sub_lt_self (g s) hε))).exists
    change t < s at h₁
    have hi := (hg s).eventually_lt ((hg t).add_const ε) (show g s < g t + ε by linarith only [h₂])
    simp only [min_eq_left hs.le,min_eq_left (h₁.trans hs).le] at hi
    exact ⟨t,h₁,hi.mono fun _ h' => h'.le⟩
  exact .of_forall fun _ _ h' => (h h').elim

theorem stable (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hu : (U : Filter ℕ) ≤ atTop) :
    ∀ᵐ s : ℝ, volume (frontier (thickening s K)) = 0 ∧ Stable hK ν a U s := by
  have hf := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume)
    (fun r : ℝ => (isClosed_frontier (s := thickening r K)).measurableSet)
    (frontier_thickening_disjoint K)
  have hb : ∀ᵐ s : ℝ, volume (frontier (thickening s K)) = 0 :=
    ae_iff.mpr (measure_mono_null (fun _ hx => pos_iff_ne_zero.mpr hx) (hf.measure_zero volume))
  have ht := ae_all_iff.mpr fun r : ℚ => ae_all_iff.mpr fun q : ℚ =>
    regular hK hν ha hu r q
  filter_upwards [hb,ht] with s hs he
  refine ⟨hs,?_⟩
  intro q hq
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn hq
  exact he r q h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
