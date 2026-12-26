module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale.Envelope

/-! Uniform estimates for the normalized signed harmonic words on long records. The constant is chosen before the number of labels, the gap and the positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale

open Filter MeasureTheory Threshold
open Qualification (amplitude amplitude_pos)
open Long.Profile (gain Selected Bounds)
variable {ι : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {x : ι → Site} {R r i j v : ℕ} {t δ ε C ρ γ η : ℝ}

/-- Uniform over words, at the radii specified by the predicate. -/
def Restricted (ν : ProbabilityMeasure (SpinConfiguration 2)) (η C : ℝ) (P : ℕ → Prop) :=
  ∀ H : ℝ, 1 ≤ H → ∀ t : ℝ, 0 < t → t ≤ 1 →
  ∀ᶠ v : ℕ in atTop, P v →
    ∀ {ι : Type} [Fintype ι] (x : ι → Site), Gap x (t*(2:ℝ)^v) →
      (∀ i, (∑ j, t*(2:ℝ)^v / dist (x i) (x j)) ≤ H) → ∀ q : ι → Label,
        let D := C * (H/t)^(gain η)
        kernel ν (2^v) q x ≤ scale q (Real.sqrt D) D

def Control (ν : ProbabilityMeasure (SpinConfiguration 2)) (η C : ℝ) :=
  Restricted ν η C (Selected ν η)

/-- A sequence may be priced on one set of radii common to all
fixed separation parameters. -/
def Along {α : Type*} (ν : ProbabilityMeasure (SpinConfiguration 2)) (η C : ℝ)
    (f : Filter α) (v : α → ℕ) : Prop :=
  ∃ P : ℕ → Prop, (∀ᶠ a in f, P (v a)) ∧ Restricted ν η C P

theorem Control.along {α : Type*} {f : Filter α} {v : α → ℕ} (hc : Control ν η C)
    (hs : ∀ᶠ a in f, Selected ν η (v a)) : Along ν η C f v :=
  ⟨_,hs,hc⟩

theorem Along.comp {α β : Type*} {f : Filter α} {g : Filter β} {v : α → ℕ}
    {u : β → α} (hc : Along ν η C f v) (hu : Tendsto u g f) :
    Along ν η C g (v ∘ u) := by
  obtain ⟨P,hp,h⟩ := hc
  exact ⟨P,hu.eventually hp,h⟩

theorem restricted {P : ℕ → Prop} {A : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hη' : η < 1/8) (hA : 0 < A)
    (hbounds : ∀ k : ℕ, ∀ᶠ v : ℕ in atTop, P v →
      ∀ j ≤ k, Bounds ν ρ (gain η) A v j) :
    ∃ C : ℝ, 0 < C ∧ Restricted ν η C P := by
  obtain ⟨e,C,he,hC,hrow⟩ := row_bound hν
  let ε := min e 1
  have hε : 0 < ε := lt_min he zero_lt_one
  refine ⟨envelope A C ε (gain η),envelope_pos hA hC hε _,?_⟩
  intro H hH t ht ht'
  obtain ⟨j,hj,hj'⟩ := dyadic hH ht ht' hε (min_le_right ..)
  filter_upwards [hbounds (j+2)] with v hv hs
  intro ι _ x hx hh q
  have hb := hv hs j (by omega)
  have hc := hv hs (j+2) le_rfl
  have hf := radius hb.depth hj
  have he' := sparse hx (by positivity) hh hf
  have hgap : 0 ≤ gain η := (by norm_num : (0:ℝ) ≤ 3/2).trans (Long.Profile.gain_gt hη').le
  obtain ⟨h₁,h₂⟩ := price hν hA hC hε hgap hb hc hj'
  exact normalized hν hrow hC (by positivity)
    ⟨he'.1,fun i => (he'.2 i).trans (min_le_left ..)⟩ h₁ h₂ q

theorem control {F : Critical.Spacing → SpinConfiguration 2 → Field 2}
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8) :
    ∃ C : ℝ, 0 < C ∧ Control ν η C := by
  obtain ⟨ρ,A,_,_,hA,hbounds⟩ := Long.Profile.bounds hν hF hW hη hη'
  exact restricted hν hη' hA hbounds

variable [Fintype ι]

theorem Restricted.ordered {P : ℕ → Prop} (hc : Restricted ν η C P) (ht : 0 < t) (ht' : t ≤ 1) :
    ∀ᶠ v : ℕ in atTop, P v →
      ∀ x : ι → Site, Ordered x (t*(2:ℝ)^v) → ∀ q : ι → Label,
        let D := C * (2*height (Fintype.card ι)/t)^(gain η)
        kernel ν (2^v) q x ≤ scale q (Real.sqrt D) D := by
  filter_upwards [hc (2*height (Fintype.card ι)) (by linarith only [height_one (Fintype.card ι)])
    t ht ht'] with v hv hs x hx
  exact hv hs x hx.gap (hx.sum (by positivity))

theorem Control.ordered (hc : Control ν η C) (ht : 0 < t) (ht' : t ≤ 1) :
    ∀ᶠ v : ℕ in atTop, Selected ν η v →
      ∀ x : ι → Site, Ordered x (t*(2:ℝ)^v) → ∀ q : ι → Label,
        let D := C * (2*height (Fintype.card ι)/t)^(gain η)
        kernel ν (2^v) q x ≤ scale q (Real.sqrt D) D :=
  Restricted.ordered (P := Selected ν η) hc ht ht'

theorem Restricted.separated {P : ℕ → Prop} (hc : Restricted ν η C P) (ht : 0 < t) (ht' : t ≤ 1) :
    ∀ᶠ v : ℕ in atTop, P v →
      ∀ x : ι → Site, Gap x (t*(2:ℝ)^v) → ∀ q : ι → Label,
        let D := C * (((Fintype.card ι:ℝ)+1)/t)^(gain η)
        kernel ν (2^v) q x ≤ scale q (Real.sqrt D) D := by
  filter_upwards [hc ((Fintype.card ι:ℝ)+1) (by simp) t ht ht'] with v hv hs x hx
  exact hv hs x hx (fun i => (hx.sum (by positivity) i).trans (le_add_of_nonneg_right zero_le_one))

theorem Control.separated (hc : Control ν η C) (ht : 0 < t) (ht' : t ≤ 1) :
    ∀ᶠ v : ℕ in atTop, Selected ν η v →
      ∀ x : ι → Site, Gap x (t*(2:ℝ)^v) → ∀ q : ι → Label,
        let D := C * (((Fintype.card ι:ℝ)+1)/t)^(gain η)
        kernel ν (2^v) q x ≤ scale q (Real.sqrt D) D :=
  Restricted.separated (P := Selected ν η) hc ht ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale
end
