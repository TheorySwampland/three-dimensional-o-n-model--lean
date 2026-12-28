module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus

/-! The two comparisons with the entire singlet spectrum can be
tested using only the normalized magnetic four-point function at
two fixed scales and the ratio of successive annuli. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {A : Annulus} {J : ℝ → ℝ}
    {Δ e : ℝ} {μ : Spectrum} {L : Line Q}

theorem Radial.test_iff (d : Radial Q Δ μ) (hw : WordBound Q) (hd : L.Dimension e) :
    Singlet.Test d.K Δ ⟪L.sphere 1,L.sphere 2⟫_ℝ ↔ L.Dominates μ ∧ L.Visible μ := by
  rw [hd _ one_le_two,Real.rpow_neg zero_le_two,
    ← Real.inv_rpow zero_le_two,← one_div]
  constructor
  · intro h
    have ht := h.matching d
    exact ⟨ht.dominates d hw hd,ht.visible d hw hd⟩
  rintro ⟨hu,hv⟩
  exact Singlet.test d hw hd hu hv

theorem Annulus.Selects.test_iff (h : A.Selects ν hS f Q J) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (d : Radial Q Δ μ) :
    Singlet.Test d.K Δ (J 2) ↔ Annulus.Measures J μ := by
  obtain ⟨hl,e,he⟩ := h.dimension hν hf hQ
  have hw := cluster_wick hν hS hf hQ
  have h₂ : ⟪(h.profile.line hl).sphere 1,(h.profile.line hl).sphere 2⟫_ℝ = J 2 := by
    simpa only [div_one,Annulus.Profile.line] using h.profile.product hl zero_lt_one zero_lt_two
  rw [← h₂,d.test_iff hw he]
  refine ⟨?_,h.profile.spectral hl⟩
  rintro ⟨⟨C,hC⟩,c,hc,hs⟩
  refine ⟨c,C,hc,?_⟩
  filter_upwards [hC,hs,self_mem_nhdsWithin] with r hu hv hr
  have hh : ⟪(h.profile.line hl).sphere 1,(h.profile.line hl).sphere r⁻¹⟫_ℝ = J r⁻¹ := by
    simpa only [div_one,Annulus.Profile.line] using h.profile.product hl zero_lt_one (inv_pos.mpr hr)
  rw [hh] at hu hv
  exact ⟨hv,hu⟩

/-- The annular input can be formulated entirely with bounded magnetic
windows, scalar lattice resamplings and separated magnetic kernels. -/
theorem annularSource_iff (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0) :
    AnnularSource ν hS f ↔
      ∀ Q ∈ clusterLaws ν S f, ∃ (A : Annulus) (J : ℝ → ℝ) (Δ : ℝ) (μ : Spectrum)
        (d : Radial Q Δ μ), A.Selects ν hS f Q J ∧ Singlet.Test d.K Δ (J 2) := by
  constructor
  · intro h Q hQ
    obtain ⟨A,J,Δ,μ,⟨d⟩,hs,hm⟩ := h Q hQ
    exact ⟨A,J,Δ,μ,d,hs,(hs.test_iff hν hf hQ d).mpr hm⟩
  intro h Q hQ
  obtain ⟨A,J,Δ,μ,d,hs,ht⟩ := h Q hQ
  exact ⟨A,J,Δ,μ,⟨d⟩,hs,(hs.test_iff hν hf hQ d).mp ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
