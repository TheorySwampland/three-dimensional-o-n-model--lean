module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform.Experiment

/-! Keep the two-source experiment on the very subsequence
used for the physical mirror plane. Only unheated characteristic
functions and positive graph tests occur here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open Mirror (Image Packet)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

theorem restrict (h : Realizes ν S p u Q) (hv : StrictMono v) :
    Realizes ν S p (u ∘ v) Q := by
  refine ⟨h.strict.comp hv,fun i => h.pos (v i),h.limit.1.comp hv.tendsto_atTop,?_⟩
  intro n f
  obtain ⟨ha,hb,hc⟩ := h.limit.2 n f
  exact ⟨ha,fun i => hb (v i),hc.comp hv.tendsto_atTop⟩

def Charged (h : Realizes ν S p u Q) (Δ d : ℝ) : Prop :=
  0 < d ∧ ∃ (ι κ : Type) (l : Filter ι) (m : Filter κ) (j : ι → ℕ)
      (P : ℝ × κ × ι → Exclusion.Wall.Pair),
    l.NeBot ∧ m.NeBot ∧ Exclusion.Sources l m j h P d ∧
    Uniform.Stable h (fun z : ℝ × κ × ι => j z.2.2) P (Exclusion.Delete.Exterior.limits l m) Δ

variable {h : Realizes ν S p u Q}

theorem Charged.read (hs : Charged h Δ d)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (hd : Bond.Detected Q Δ e) (hu : d ≤ 3) :
    Fourth.Sources u d := by
  obtain ⟨h₀,ι,κ,l,m,j,P,hl,hm,hg,hf⟩ := hs
  exact hf.read hg hb hν hp ht hd h₀ hu

theorem Charged.excludes (hs : Charged h Δ d)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (hd : Bond.Detected Q Δ e) : e < d := by
  obtain ⟨_,_,_,he⟩ := hd.interval hν hS h.limit
  obtain ⟨h₀,ι,κ,l,m,j,P,hl,hm,hg,hf⟩ := hs
  have hu := hf.floor hg hb hν hp ht hd h₀
  linarith only [hu,(lt_min_iff.mp he).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
