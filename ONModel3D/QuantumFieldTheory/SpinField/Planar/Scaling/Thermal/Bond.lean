module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

/-! The original nearest-neighbour heat unit. The inputs concern raw
boundary correlations, a continuum scalar line and the magnetic radial
expansion at each cluster. The output includes the full integer-axis
calibration and the thermal multiplier on each realizing sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Crossing (Spectrum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}

/-- The same leading scalar controls the real dipole on the continuum
side and annihilating tests on the lattice side. None of the heat pair,
projection norm, exponent or multiplier limits occurs in this input. -/
def Source (ν : State) (hS : IsRawField S) (f : RealTest) : Prop :=
  ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u →
    HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
    ∃ (L : Line Q) (Δ : ℝ) (μ : Spectrum),
      Nonempty (Dipole Q Δ μ) ∧ L.Dominates μ ∧ Estimate ν hS f hup L

theorem Source.predicts (h : Source ν hS f) (hν : IsFreeBoundaryState betaChi ν) :
    Predicts ν hS f (Set.Iio (11/4)) := by
  intro u hup Q hu hc
  obtain ⟨L,Δ,μ,⟨d⟩,hl,he⟩ := h u hup Q hu hc
  refine ⟨L,(he.comparison hν hu.tendsto_atTop).realizes hν hc.1,fun e hd => ?_⟩
  have ht := (lt_min_iff.mp (d.margin hν hS hc hl hd)).2
  exact Set.mem_Iio.mpr (by linarith only [ht])

theorem Source.calibration (h : Source ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : Tendsto (fun n : ℕ => Unit.p ν n / D ν n) atTop (𝓝 1) :=
  (h.predicts hν).calibration hν hf

theorem Source.onClusters (h : Source ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : Unit.OnClusters ν S f (Set.Iio (11/4)) :=
  (h.predicts hν).onClusters hν hf

theorem Source.tendsto_T (h : Source ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : Tendsto (Unit.T ν) atTop atTop :=
  Unit.tendsto_T hν hS hf (h.onClusters hν hf)

/-- All conclusions refer to the supplied realization, retaining the
spectral margin and the same exponent for both units. -/
theorem Source.joint (h : Source ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hu : StrictMono u)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) :
    ∃ (L : Line Q) (Δ : ℝ) (μ : Spectrum) (e : ℝ),
      Nonempty (Dipole Q Δ μ) ∧ L.Dominates μ ∧ L.Dimension e ∧
      e + 1/1000 < min (4*Δ) (11/4) ∧ Realizes ν hS f hup L ∧
      Unit.Scale ν u e ∧ Ratio (Unit.T ν) u (3-e) := by
  obtain ⟨L,Δ,μ,⟨d⟩,hl,he⟩ := h u hup Q hu hc
  have hr := (he.comparison hν hu.tendsto_atTop).realizes hν hc.1
  obtain ⟨e,hd⟩ := hr.dimension hν hc.1
  have hs := hr.scale hν hu.tendsto_atTop hc.1 hd (h.calibration hν hf)
  exact ⟨L,Δ,μ,e,⟨d⟩,hl,hd,d.margin hν hS hc hl hd,hr,hs,Unit.ratio hu.tendsto_atTop hs⟩

/-- If the two magnetic legs also see the line, the Wick floor gives
the lower endpoint for the two-sided relative powers. -/
theorem onClusters_of_visible (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0)
    (h : ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u →
      HasFieldLimit atTop
        (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
      ∃ (L : Line Q) (Δ : ℝ) (μ : Spectrum),
        Nonempty (Dipole Q Δ μ) ∧ L.Dominates μ ∧ L.Visible μ ∧ Estimate ν hS f hup L) :
    Unit.OnClusters ν S f (Set.Ioo 1 (11/4)) := by
  refine Predicts.onClusters (hS := hS) ?_ hν hf
  intro u hup Q hu hc
  obtain ⟨L,Δ,μ,⟨d⟩,hl,hv,he⟩ := h u hup Q hu hc
  refine ⟨L,(he.comparison hν hu.tendsto_atTop).realizes hν hc.1,fun e hd => ?_⟩
  have ht := (lt_min_iff.mp (d.margin hν hS hc hl hd)).2
  have hb := d.lower_bound hν hS hc hv hd
  exact ⟨by linarith only [d.lower, hb], by linarith only [ht]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
