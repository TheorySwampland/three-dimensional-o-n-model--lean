module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

/-! A charged two-source experiment at the critical temperature
gives the four-leg floor. Its measured magnetic moments refer to
a single unit-annulus law. The two cuts use the limiting radial
energy of the charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Exclusion
open Exclusion.Delete.Exterior (limits)
open Exclusion.Wall.Separation (Annulus)
open Mirror (Image Packet)
open Crossing (Spectrum)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hS : IsRawField S} {p : RealTest} {u : ℕ → ℕ} {Q M : FieldLaw 2}
    {d Δ e : ℝ} {h : Realizes ν S p u Q}

structure Source (h : Realizes ν S p u Q) (Δ d : ℝ) where
  Label : Type
  limit : Filter Label
  active : limit.NeBot
  index : Label → ℕ
  large : Tendsto index limit atTop
  pair : Label → Wall.Pair
  positive : 0 < d
  bound : ∃ A, SourceBounds limit (u ∘ index) pair d A
  exchange : ∀ᶠ i in limit, Detection.Mixing.error (pair i) ≤ 1/8
  decay : ∃ α D, d < α ∧ Detection.Decay limit (u ∘ index) pair α d D
  field : FieldLaw 2
  fixed : Annulus.Fixed h index pair limit field Δ
  singular : (Q.toMeasure.map (Annulus.read 1)).MutuallySingular
    (field.toMeasure.map (Annulus.read 1))

theorem Source.read (s : Source h Δ d)
    (hb : Bond.Recovers ν hS p) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hd : Bond.Detected Q Δ e) (hu : d ≤ 3) :
    Fourth.Sources u d := by
  let _ := s.active
  obtain ⟨A,ha⟩ := s.bound
  obtain ⟨α,D,hα,hg⟩ := s.decay
  have hq := hb.scales hν hp h.cluster hd
  obtain ⟨F⟩ := family s.fixed hν hS hp s.large ht ha hq hd s.singular
  have hn := h.strict.tendsto_atTop.comp s.large
  have hm : Marks s.limit (u ∘ s.index) s.pair d A :=
    ⟨ha,ha.mean ht s.positive hn,fun t ht => ⟨_,⟨F.row ⟨t,ht⟩⟩⟩,s.exchange,
      hg.mixing ht (s.positive.trans hα).le hα ha hn (F.row ⟨1,one_pos⟩).normalize⟩
  exact prepare F hb hν hp ht h.strict.tendsto_atTop s.large hm s.positive hu hα hg

theorem Source.floor (s : Source h Δ d)
    (hb : Bond.Recovers ν hS p) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hd : Bond.Detected Q Δ e) :
    4 * Δ ≤ d := by
  rcases le_total d 3 with hu|hu
  · exact (s.read hb hν hp ht hd hu).exponent ht hν hS hp h.strict h.limit.1 hd
  obtain ⟨_,hl,_⟩ := hd.interval hν hS h.limit
  linarith only [hl,hu]

variable {ι κ : Type} {l : Filter ι} {m : Filter κ} {j : ι → ℕ}
    {P : ℝ × κ × ι → Wall.Pair}

/-- Form the critical source on the nested lattice, localization and
exterior filters. Only the prescribed unit-annulus moments and the
singularity test there are required as magnetic data. -/
theorem exterior [l.NeBot] [m.NeBot] (ht : Current.BoundedTwist)
    (hd : 0 < d) (hj : Tendsto j l atTop)
    (hi : Delete.Exterior.Near (limits l m) (fun z => u (j z.2.2)) P d)
    (ho : Delete.Exterior.Far (limits l m) (fun z => u (j z.2.2)) P)
    (he : ∃ V D L, Delete.Exterior.Represents l m V d P ∧
      Delete.Exterior.Decay l m (u ∘ j) V d D L)
    (hr : ∀ᶠ z in limits l m, Detection.Mixing.error (P z) ≤ 1/8)
    (hg : ∃ α D, d < α ∧ Detection.Decay (limits l m) (fun z => u (j z.2.2)) P α d D)
    (hf : Annulus.Fixed h (fun z : ℝ × κ × ι => j z.2.2) P (limits l m) M Δ)
    (hs : (Q.toMeasure.map (Annulus.read 1)).MutuallySingular
      (M.toMeasure.map (Annulus.read 1))) :
    Nonempty (Source h Δ d) := by
  have hn : (limits l m).NeBot := by
    constructor
    intro he
    have hx : ∀ᶠ _ in limits l m, False := by simp [he]
    rw [Delete.Exterior.limits,eventually_curry_iff] at hx
    obtain ⟨_,hy⟩ := hx.exists
    rw [eventually_curry_iff] at hy
    exact hy.exists.choose_spec.exists.choose_spec
  obtain ⟨V,D,L,hy,hv⟩ := he
  exact ⟨⟨_,_,hn,fun z => j z.2.2,Delete.Exterior.lift hj,P,hd,
    hv.sourceBounds ht (h.strict.tendsto_atTop.comp hj) hy hi ho,hr,hg,M,hf,hs⟩⟩

/-- In the common physical image it suffices to prepare the
positive charge at the unheated lattice temperatures. -/
theorem physical (hb : Bond.Recovers ν hS p) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (ht : Current.BoundedTwist)
    (raw : ∀ (n : ℕ → ℕ) (Q : FieldLaw 2) (Δ e : ℝ), Realizes ν S p n Q →
      Bond.Detected Q Δ e →
      ∀ r X Y, Packet ν (e+1) n r X → Packet ν (e+1) n r Y →
      ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ (I : Image ν (n ∘ v) (X ∘ v) (Y ∘ v))
        (μ : Spectrum) (h : Realizes ν S p (n ∘ v) Q),
        Nonempty (Bond.Radial Q Δ μ) ∧ Neutral.Ground I.P I.vacuum Δ e μ ∧
        ∀ χ, I.P.bottom χ < 3 → Nonempty (Source h Δ (I.P.bottom χ))) :
    Fourth.Physical ν S p := by
  apply Neutral.physical hν hS
  intro n hn Q Δ e hs hQ hd r X Y hx hy
  obtain ⟨v,hv,I,μ,h,hμ,hg,hc⟩ := raw n Q Δ e ⟨hs,hn,hQ⟩ hd r X Y hx hy
  refine ⟨v,hv,I,μ,hμ,hg,fun χ hχ => ?_⟩
  obtain ⟨s⟩ := hc χ hχ
  exact s.read hb hν hp ht hd hχ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform
end
