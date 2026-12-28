module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Erase

/-! Finite wall constructions. Start with magnetic observability on
an open region. A chamber may be erased using an exterior expression.
A separated piece may be removed by a comparison with the mixture
of compatible charges. These steps are stable under measurable maps. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}
open QFTInfra.Foundation
open Recovery (location)

variable {Γ Δ : Type*} [MeasurableSpace Γ] [MeasurableSpace Δ]
  {X : Field 2 → Γ} {D : ι → Set Site}

def Nearby (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (D : ι → Set Site) (X : Field 2 → Γ) : Prop :=
  ∃ U, Seen Q U X ∧ (∀ x ∈ U, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t) ∧
    ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' U ⊆ D i

theorem Nearby.comp (ha : Nearby h l j t D X) {f : Γ → Δ} (hf : Measurable f) :
    Nearby h l j t D (f ∘ X) := by
  obtain ⟨U,hU,hr,hs⟩ := ha
  exact ⟨U,hU.comp hf,hr,hs⟩

inductive Surface (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (t : ℝ) (X : Field 2 → Γ) : (ι → Set Site) → Prop where
  | region {U : Set (Point 2)} {D : ι → Set Site} (hs : Seen Q U X)
      (hd : ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' U ⊆ D i) : Surface h l j t X D
  | enlarge {D B : ι → Set Site} (hs : Surface h l j t X D) (hd : ∀ᶠ i in l, D i ⊆ B i) :
      Surface h l j t X B
  | chamber {D : ι → Set Site} {A : ι → Finset Site} (hs : Surface h l j t X D)
      (he : Surface h l j t X (fun i => (A i : Set Site)ᶜ)) :
      Surface h l j t X (fun i => (D i \ (A i : Set Site)) ∪ (rim (A i) : Set Site))
  | erase {H D J : ι → Set Site} {Λ : Type} [Countable Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
      {w : ProbabilityMeasure Λ} {V : ι → Λ → ProbabilityMeasure Spin}
      (hs : Surface h l j t X H) (hd : Surface h l j t X D)
      (he : ∀ᶠ i in l, D i ∩ H i ⊆ J i)
      (hu : ∀ a, ∃ B, Nearby h l j t B X ∧
        Dominates l (fun i => H i ∪ B i) (fun _ => vacuum) (fun i => (V i a).toMeasure) ∧
        Dominates l (fun i => D i ∪ B i) (fun _ => vacuum) (fun i => (V i a).toMeasure))
      (hm : Dominates l (fun i => H i ∪ D i) (fun i => mix w (V i))
        (fun i => replaced (H i) (J i))) : Surface h l j t X J

theorem Surface.comp (ha : Surface h l j t X D) {f : Γ → Δ} (hf : Measurable f) :
    Surface h l j t (f ∘ X) D := by
  induction ha with
  | region hs hd => exact .region (hs.comp hf) hd
  | enlarge _ hd ih => exact .enlarge ih hd
  | chamber _ _ ih ih' => exact .chamber ih ih'
  | erase _ _ he hu hm ih ih' =>
    refine .erase ih ih' he (fun a => ?_) hm
    obtain ⟨B,hB,h₁,h₂⟩ := hu a
    exact ⟨B,hB.comp hf,h₁,h₂⟩

variable [MeasurableSingletonClass Γ] {b : (Annulus t → ℝ) → Γ}

theorem Nearby.localized (ha : Nearby h l j t D (b ∘ Annulus.read t))
    (hb : Measurable b) (hS : IsRawField S) : Localized h l j D id b := by
  obtain ⟨_,hs,hu,hd⟩ := ha
  exact hs.localized hb hS hu hd

theorem Surface.access [Countable Γ] (ha : Surface h l j t (b ∘ Annulus.read t) D)
    (hb : Measurable b) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) : Access h l j D id b := by
  induction ha with
  | region hs hd => exact Seen.access (g := id) (b := b) hs hb hν hS hj hd
  | enlarge _ hd ih => exact ih.mono hd
  | chamber _ _ ih ih' => exact ih.chamber ih' hb hν hS hj
  | erase _ _ he hu hm ih ih' =>
    refine ih.erase ih' hb hν hS hj he (fun a => ?_) hm
    obtain ⟨B,hB,h₁,h₂⟩ := hu a
    exact ⟨B,hB.localized hb hS,h₁,h₂⟩

theorem Surface.realize [Countable Γ] (ha : Surface h l j t (b ∘ Annulus.read t) H)
    (hd : Nearby h l j t D (b ∘ Annulus.read t))
    (hb : Measurable b) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) :
    ∃ L : ι → Spin → Γ, (∀ i, DependsOn (L i) (H i)) ∧ Table h l j id L b ∧
      Tight l L ∧ ∀ k, Strong h l j t D (entry L k) := by
  obtain ⟨L,hl,ht⟩ := (ha.access hb hν hS hj).table hb hν hS hj
  exact ⟨L,hl,ht,ht.tight,ht.localized hν hS hj (hd.localized hb hS)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
