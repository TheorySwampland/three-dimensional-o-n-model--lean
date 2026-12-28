module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform.Dilation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Source

/-! A critical two-source experiment can be used directly for the
magnetic four-leg bound. The extra comparison involves differences
of unit-annulus characteristic functions and no heated row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Exclusion
open Exclusion.Wall (Pair vacuum)
open Exclusion.Wall.Separation
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open scoped Topology

variable {ι : Type} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ} {Q M : FieldLaw 2}
    {d A Δ e : ℝ} {j : ι → ℕ} {f : ι → Pair} {h : Realizes ν S p u Q}

variable {κ : Type} {m : Filter κ} {P : ℝ × κ × ι → Pair} {hS : IsRawField S}

theorem Stable.read [l.NeBot] [m.NeBot]
    (hs : Stable h (fun z : ℝ × κ × ι => j z.2.2) P (Delete.Exterior.limits l m) Δ)
    (hsrc : Sources l m j h P d)
    (hb : Bond.Recovers ν hS p) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hd : Bond.Detected Q Δ e)
    (hd₀ : 0 < d) (hd₁ : d ≤ 3) : Fourth.Sources u d := by
  let _ := Exclusion.limits_neBot (l := l) (m := m)
  have hj : Tendsto (fun z : ℝ × κ × ι => j z.2.2) (Delete.Exterior.limits l m) atTop :=
    Delete.Exterior.lift hsrc.diverges
  have hn := h.strict.tendsto_atTop
  obtain ⟨V,D,L,hy,hv⟩ := hsrc.exterior
  obtain ⟨_,ha⟩ := hv.sourceBounds ht (hn.comp hsrc.diverges) hy hsrc.inside hsrc.outside
  obtain ⟨_,_,hα,hg⟩ := hsrc.gap
  have hm := hsrc.magnetic.marks hj hν hS hp ht hd₀ ha hsrc.rotation hα hg
  obtain ⟨F⟩ := hs.family hsrc.magnetic hν hS hp hj (hb.scales hν hp h.cluster hd) hd
  exact prepare F hb hν hp ht hn hj hm hd₀ hd₁ hα hg

theorem Stable.floor [l.NeBot] [m.NeBot]
    (hs : Stable h (fun z : ℝ × κ × ι => j z.2.2) P (Delete.Exterior.limits l m) Δ)
    (hsrc : Sources l m j h P d)
    (hb : Bond.Recovers ν hS p) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hd : Bond.Detected Q Δ e)
    (hd₀ : 0 < d) : 4 * Δ ≤ d := by
  rcases le_total d 3 with he|he
  · exact (hs.read hsrc hb hν hp ht hd hd₀ he).exponent ht hν hS hp h.strict h.limit.1 hd
  obtain ⟨_,hl,_⟩ := hd.interval hν hS h.limit
  linarith only [hl,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform
end
