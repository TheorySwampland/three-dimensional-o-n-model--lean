module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Countable

/-! The planar part of a heated channel can be tested with a countable
family of raw four-site experiments. All channels of one limiting law
use the same spectral measure family and energy as its dipoles. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory
open Infrared (Dipole Radial ComparisonAtScale)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η : ℝ} {L : ℕ → Infrared.Row}

namespace Reconstruction.Spectral

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : RealTest}
  {T : ℕ → ℝ} {q c C : ℝ} {u : ℕ → ℕ} {Q Y : FieldLaw 2}
  {μ : Crossing.Spectrum} {Δ : ℝ}

/-- The comparison uses the actual temperature and spacing, even if the
favorable indices depend on all three probe parameters. -/
def Rows (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (P Y : FieldLaw 2) (μ : Crossing.Spectrum) : Prop :=
  Envelope μ ∧ ∀ (g : Crossing.Sector) (w : ℂ), w ∈ probes → ∀ k : ℕ,
    RowTest T q u hu P (profile P) Y (close μ g w k)

theorem rows_iff (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate NonGaussian.betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c)
    (hY : Y ∈ Infrared.cluster P (profile P)) (hs : Scales Y Δ) :
    Rows T q u h.pos P Y μ ↔ Test S Y μ := by
  refine ⟨fun he => ⟨he.1,fun g w hw k =>
    (he.2 g w hw k).realization hS h hT hq hz hl ho hg hc⟩,?_⟩
  intro he
  obtain ⟨t, ht, hy⟩ := ho.realize hY
  refine ⟨he.1,?_⟩
  intro g w hw k
  have hv (b : ℕ → Length.Band) (a z : ℕ → Spacing) (hr : Realization S b a z Y) :
      ∀ᶠ j in atTop, close μ g w k (b j) (a j) := by
    have hi := probes_interior hw
    have ht' := ((raw_limit hr hS hs g hi).sub_const (Crossing.Spectrum.value μ w g)).abs
    rw [he.eq hr hS hs g hi, sub_self,abs_zero] at ht'
    exact ht'.eventually_le_const (by positivity : 0 < 1 / (k+1:ℝ))
  have hd := ho.eventual_rows hS h hT hq hz hl hg hc (Y := Y) (A := close μ g w k)
    hv (s := Real.exp ∘ t) (fun _ => Real.exp_pos _) (Real.tendsto_exp_atTop.comp ht) hy.1
  exact ⟨Real.exp ∘ t,fun _ => Real.exp_pos _,Real.tendsto_exp_atTop.comp ht,hy.1,
    (hd.mono fun _ h' => h'.frequently).frequently⟩

end Reconstruction.Spectral

def SectorTests (S : LatticeFamily) (L : ℕ → Infrared.Row) (P : FieldLaw 2) (η : ℝ)
    (resolve : FieldLaw 2 → Crossing.Spectrum → Prop) : Prop :=
  ContinuousOn axisDimension (Infrared.cluster P (profile P)) →
  (∃ ε > (0 : ℝ), ∀ Y ∈ Infrared.cluster P (profile P), Y ∈ family S ∧
    Scales Y (axisDimension Y) ∧ 1/2 + ε ≤ axisDimension Y ∧ axisDimension Y + ε ≤ 3/4 ∧
    Strict (profile Y) η ∧ Conformal (componentKernel Y) (axisDimension Y)) →
  ∃ (H A : Dipole) (E : FieldLaw 2 → ℝ) (α γ D : ℝ),
    Geometry H A ∧ LowerSemicontinuousOn E (Infrared.cluster P (profile P)) ∧
    0 < α ∧ 0 < γ ∧ 0 < D ∧
    (∀ Y ∈ Infrared.cluster P (profile P),
      (∃ μ : Crossing.Spectrum, resolve Y μ ∧
        Crossing.Spectrum.SpinBound μ ∧ ∀ᵐ x ∂μ .singlet, E Y ≤ x.1) ∧
      ∃ p > (0 : ℝ), Radial Y H A (axisDimension Y) (E Y) α p 1 D) ∧
    ComparisonAtScale L P (profile P) E H ∧
    Infrared.Reconstruction L P (profile P) E H A γ

theorem SectorTests.transfer {A B : FieldLaw 2 → Crossing.Spectrum → Prop}
    (h : SectorTests S L P η A)
    (hu : ∀ Y ∈ Infrared.cluster P (profile P), Y ∈ family S → Scales Y (axisDimension Y) →
      ∀ μ, A Y μ → B Y μ) : SectorTests S L P η B := by
  intro hc hd
  obtain ⟨H,A',E,α,γ,D,hg,hl,ha,hb,hD,hY,ht,hr⟩ := h hc hd
  obtain ⟨_,_,he⟩ := hd
  refine ⟨H,A',E,α,γ,D,hg,hl,ha,hb,hD,?_,ht,hr⟩
  intro Y h
  obtain ⟨⟨μ,hm,hs,hE⟩,hp⟩ := hY Y h
  obtain ⟨hf,hy,_⟩ := he Y h
  exact ⟨⟨μ,hu Y h hf hy μ hm,hs,hE⟩,hp⟩

def SpectralTests (S : LatticeFamily) (L : ℕ → Infrared.Row) (P : FieldLaw 2) (η : ℝ) :=
  SectorTests S L P η (Reconstruction.Spectral.Test S)

theorem SpectralTests.resolutionTests (h : SpectralTests S L P η) (hS : IsRawField S) :
    ResolutionTests S L P η := by
  refine SectorTests.transfer (A := Reconstruction.Spectral.Test S)
    (B := fun Y μ => Crossing.Resolution (componentKernel Y 4) (axisDimension Y) μ) h ?_
  rintro Y _ ⟨_,_,_,hf⟩ hy μ hm
  exact hm.resolution hf hS hy

theorem ResolutionTests.spectralTests (h : ResolutionTests S L P η) (hS : IsRawField S) :
    SpectralTests S L P η := by
  refine SectorTests.transfer (B := Reconstruction.Spectral.Test S)
    (A := fun Y μ => Crossing.Resolution (componentKernel Y 4) (axisDimension Y) μ) h ?_
  rintro Y _ ⟨_,_,_,hf⟩ hy μ hm
  exact (Reconstruction.Spectral.test_iff hf hS hy).mpr hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
