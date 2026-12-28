module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Charge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Source

/-! A positive source experiment may use a finer filter for the
magnetic law. All marks, decay tests and annulus readings are
required on that one filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open Mirror (Image Packet)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Exclusion

def Refined (h : Realizes ν S p u Q) (Δ d : ℝ) : Prop :=
  0 < d ∧ ∃ (ι : Type) (l : Filter ι) (j : ι → ℕ) (P : ι → Wall.Pair),
    l.NeBot ∧ Tendsto j l atTop ∧ Magnetic l j P h ∧
    (∃ D, Marks l (u ∘ j) P d D) ∧
    (∃ α D, d < α ∧ Detection.Decay l (u ∘ j) P α d D) ∧ Uniform.Stable h j P l Δ

variable {h : Realizes ν S p u Q}

theorem Refined.of_marks {ι : Type} {l : Filter ι} [l.NeBot] {j : ι → ℕ} {P : ι → Wall.Pair}
    (h₀ : 0 < d) (hj : Tendsto j l atTop) (hm : Magnetic l j P h)
    (hg : ∃ D, Marks l (u ∘ j) P d D) (hα : ∃ α D, d < α ∧ Detection.Decay l (u ∘ j) P α d D)
    (hs : Uniform.Stable h j P l Δ) : Refined h Δ d :=
  ⟨h₀,ι,l,j,P,inferInstance,hj,hm,hg,hα,hs⟩

theorem Charged.refined (hs : Charged h Δ d)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Current.BoundedTwist) : Refined h Δ d := by
  obtain ⟨h₀,ι,κ,l,m,j,P,hl,hm,hsrc,hf⟩ := hs
  let _ := Exclusion.limits_neBot (l := l) (m := m)
  have hj : Tendsto (fun z : ℝ × κ × ι => j z.2.2) (Delete.Exterior.limits l m) atTop :=
    Delete.Exterior.lift hsrc.diverges
  obtain ⟨V,D,L,hy,hv⟩ := hsrc.exterior
  obtain ⟨_,ha⟩ := hv.sourceBounds ht (h.strict.tendsto_atTop.comp hsrc.diverges)
    hy hsrc.inside hsrc.outside
  obtain ⟨α,C,hα,hg⟩ := hsrc.gap
  have hw := hsrc.magnetic.marks hj hν hS hp ht h₀ ha hsrc.rotation hα hg
  exact .of_marks h₀ hj hsrc.magnetic ⟨_,hw⟩ ⟨α,C,hα,hg⟩ hf

theorem Refined.read (hr : Refined h Δ d)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (hd : Bond.Detected Q Δ e) (hu : d ≤ 3) : Fourth.Sources u d := by
  obtain ⟨h₀,ι,l,j,P,hl,hj,hm,⟨_,hg⟩,⟨_,_,hα,hg'⟩,hs⟩ := hr
  obtain ⟨F⟩ := hs.family hm hν hS hp hj (hb.scales hν hp h.cluster hd) hd
  exact Uniform.prepare F hb hν hp ht h.strict.tendsto_atTop hj hg h₀ hu hα hg'

theorem Refined.floor (hr : Refined h Δ d)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (hd : Bond.Detected Q Δ e) : 4 * Δ ≤ d := by
  rcases le_total d 3 with hu|hu
  · exact (hr.read hν hp hb ht hd hu).exponent ht hν hS hp h.strict h.limit.1 hd
  obtain ⟨_,hl,_⟩ := hd.interval hν hS h.limit
  linarith only [hl,hu]

theorem Refined.excludes (hr : Refined h Δ d)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (hd : Bond.Detected Q Δ e) : e < d := by
  obtain ⟨_,_,_,he⟩ := hd.interval hν hS h.limit
  linarith only [hr.floor hν hp hb ht hd,(lt_min_iff.mp he).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
