module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Estimate

/-! Thermal information may be recovered after further extraction.
No subsequence-independent identification of the radial Hilbert space,
the thermal line or the spectral measures is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Crossing (Spectrum)
open scoped Topology

/-- Detection solely in the continuum magnetic law. -/
def Detected (Q : FieldLaw 2) (Δ e : ℝ) : Prop :=
  ∃ (L : Line Q) (μ : Spectrum), Nonempty (Radial Q Δ μ) ∧
    L.Dimension e ∧ L.Dominates μ ∧ L.Visible μ

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {Δ Δ' e e' : ℝ}

theorem Detected.unique (h : Detected Q Δ e) (h' : Detected Q Δ' e') :
    Δ = Δ' ∧ e = e' := by
  obtain ⟨L,μ,⟨d⟩,hd,hu,hl⟩ := h
  obtain ⟨L',μ',⟨d'⟩,hd',hu',hl'⟩ := h'
  exact ⟨d.dimension_unique d',d.energy_unique d' hd hd' hu hl hu' hl'⟩

theorem Detected.interval (h : Detected Q Δ e) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hc : HasFieldLimit atTop (fun i => law ν S z (a i)) Q) :
    1/2 < Δ ∧ Δ ≤ 3/4 ∧ 2*Δ ≤ e ∧ e + 1/1000 < min (4*Δ) (11/4) := by
  obtain ⟨L,μ,⟨d⟩,hd,hu,hl⟩ := h
  exact ⟨d.lower,d.upper,d.interval hν hS hc hd hu hl⟩

/-- Both the magnetic and thermal data may be chosen anew on the
further subsequence. The boundary criterion involves only the original
spin law and bounded continuous observations of its magnetic field. -/
def Recovers (ν : State) (hS : IsRawField S) (f : RealTest) : Prop :=
  ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u →
    HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
    ∃ (v : ℕ → ℕ) (L : Line Q) (Δ : ℝ) (μ : Spectrum), StrictMono v ∧
      Nonempty (Radial Q Δ μ) ∧ L.Dominates μ ∧ L.Visible μ ∧
      Estimate ν hS f (u := u ∘ v) (fun i => hup (v i)) L

theorem Recovers.extract (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hu : StrictMono u)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) :
    ∃ (v : ℕ → ℕ) (L : Line Q) (Δ e : ℝ), StrictMono v ∧ Detected Q Δ e ∧
      L.Dimension e ∧ Realizes ν hS f (u := u ∘ v) (fun i => hup (v i)) L := by
  obtain ⟨v,L,Δ,μ,hv,hd,ht,hl,he⟩ := h u hup Q hu hc
  have hc' := hc.1.comp hv.tendsto_atTop
  have hr := (he.comparison hν (hu.comp hv).tendsto_atTop).realizes hν hc'
  obtain ⟨e,he'⟩ := hr.dimension hν hc'
  exact ⟨v,L,Δ,e,hv,⟨L,μ,hd,he',ht,hl⟩,he',hr⟩

/-- Calibration is common to all integer radii even when the initial
estimate is available only after a further extraction. -/
theorem Recovers.calibration (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : Tendsto (fun n : ℕ => Unit.p ν n / D ν n) atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun v hv => ?_
  obtain ⟨w,_,hw⟩ := strictMono_subseq_of_tendsto_atTop hv
  have hs : StrictMono (fun n : ℕ => n + 1) := strictMono_id.add_const 1
  have hp (i : ℕ) : 0 < v (w (i+1)) := Nat.zero_lt_of_lt (hw (Nat.succ_pos i))
  obtain ⟨k,Q,hk,hc,_⟩ := probe_extract hν hS hf (vanishing_reciprocal (hw.comp hs) hp)
  have hm := (hw.comp hs).comp hk
  obtain ⟨l,L,_,_,hl,_,_,hr⟩ := h.extract hν hm (hup := fun i => hp (k i)) hc
  exact ⟨fun i => w (k (l i) + 1),
    hr.calibration hν (hm.comp hl).tendsto_atTop (hc.1.comp hl.tendsto_atTop)⟩

/-- One subsequential dimension forces the actual full realizing
sequence to use that dimension. -/
theorem Recovers.scale (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hu : StrictMono u)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    (hd : Detected Q Δ e) : Unit.Scale ν u e := by
  intro a ha
  refine tendsto_of_subseq_tendsto fun v hv => ?_
  obtain ⟨w,_,hw⟩ := strictMono_subseq_of_tendsto_atTop hv
  have hc' : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f)
      (reciprocal (u (v (w i))) (hup (v (w i))))) Q :=
    ⟨hc.1.comp hw.tendsto_atTop,fun n g => ⟨(hc.2 n g).1,fun i => (hc.2 n g).2.1 _,
      (hc.2 n g).2.2.comp hw.tendsto_atTop⟩⟩
  obtain ⟨l,L,Δ',e',hl,hd',he',hr⟩ :=
    h.extract hν (hu.comp hw) (hup := fun i => hup (v (w i))) hc'
  have he := (hd.unique hd').2
  subst e'
  exact ⟨fun i => w (l i),hr.scale hν ((hu.comp hw).comp hl).tendsto_atTop
    (hc'.1.comp hl.tendsto_atTop) he' (h.calibration hν hf) a ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
