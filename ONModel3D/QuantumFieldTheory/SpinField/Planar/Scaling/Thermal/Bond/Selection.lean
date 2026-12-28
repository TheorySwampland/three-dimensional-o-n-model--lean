module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

/-! A single further recovery on each realizing sequence is enough.
At the original probe limit the magnetic and thermal exponents are
unique, although neither the scalar line nor its spectral resolution
needs to have been chosen globally. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}

theorem Recovers.joint (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hu : StrictMono u)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) :
    ∃ Δ e : ℝ, Detected Q Δ e ∧ 1/2 < Δ ∧ Δ ≤ 3/4 ∧ 2*Δ ≤ e ∧
      e + 1/1000 < min (4*Δ) (11/4) ∧ Unit.Scale ν u e ∧ Ratio (Unit.T ν) u (3-e) := by
  obtain ⟨_,_,Δ,e,_,hd,_⟩ := h.extract hν hu hc
  obtain ⟨hl,hu',hb,hm⟩ := hd.interval hν hS hc
  have hs := h.scale hν hf hu hc hd
  exact ⟨Δ,e,hd,hl,hu',hb,hm,hs,Unit.ratio hu.tendsto_atTop hs⟩

theorem Recovers.onClusters (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : Unit.OnClusters ν S f (Set.Ioo 1 (11/4)) := by
  intro u hup Q hu hc
  obtain ⟨Δ,e,_,hl,_,hb,hm,hs,_⟩ := h.joint hν hf hu hc
  exact ⟨e,⟨by linarith only [hl,hb],by linarith only [(lt_min_iff.mp hm).2]⟩,hs⟩

theorem Recovers.tendsto_T (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : Tendsto (Unit.T ν) atTop atTop :=
  (h.onClusters hν hf).tendsto_T hν hS hf fun _ he => he.2

/-- The same numerical gap applies at all sufficiently large dyadic
steps. No uniformity in the choice of the scalar line is assumed. -/
theorem Recovers.doubling (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∀ᶠ n in atTop, 2 ^ (1/1000 - 11/4 : ℝ) * Unit.p ν n < Unit.p ν (2*n) := by
  have hs : Unit.OnClusters ν S f (Set.Iio (11/4 - 1/1000)) := by
    intro u hup Q hu hc
    obtain ⟨_,e,_,_,_,_,hm,ht,_⟩ := h.joint hν hf hu hc
    exact ⟨e,Set.mem_Iio.mpr (by linarith only [(lt_min_iff.mp hm).2]),ht⟩
  obtain ⟨hl,hu⟩ := Unit.doubling_bounded hν
  obtain ⟨e,he,he'⟩ := hs.read_doubling hν hS hf
    (isLeast_mapClusterPt_liminf hu.isCoboundedUnder_ge hl).1
  have ht : (2 : ℝ) ^ (1/1000 - 11/4 : ℝ) < liminf (Unit.doubling ν) atTop := by
    rw [he']
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [Set.mem_Iio.mp he])
  exact (eventually_lt_of_lt_liminf ht hl).mono fun n hn =>
    (lt_div_iff₀ (Unit.p_pos hν n)).mp hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
