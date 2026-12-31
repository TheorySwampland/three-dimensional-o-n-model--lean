module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Group
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Use a common report test on the two trees, including outcomes
of zero probability on one tree. This keeps all fitted conditional
probabilities fixed when passing to the comparison law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open NonGaussian ProbabilityTheory
open Real (exp)
local notation "Σ₂" => SpinConfiguration 2

variable {T Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ ν : Measure Ω} {L : Layout T} {Z : Survey T Ω}
    {r : T → Ω → Y} {g : T → Ω → ℝ} {J : Finset T} {P : T → Prop}
    {r₀ k : ℕ} {D χ ε : ℝ}

theorem Bounded.through {f : Ω → ℝ} {R : Ω → Y} (hf : Bounded f)
    (hm : Measurable[MeasurableSpace.comap R inferInstance] f) :
    ∃ h : Y → ℝ, Bounded h ∧ f = h ∘ R := by
  obtain ⟨h,hh,he⟩ := hm.exists_eq_measurable_comp
  refine ⟨fun y => min 1 (max 0 (h y)),
    ⟨measurable_const.min (measurable_const.max hh),
      fun _ => le_min zero_le_one (le_max_left _ _),fun _ => min_le_left _ _⟩,?_⟩
  funext x
  change f x = min 1 (max 0 ((h ∘ R) x))
  rw [← he,max_eq_right (hf.lower x),min_eq_right (hf.upper x)]

def vector (r : T → Ω → Y) (J : Finset T) (ω : Ω) (i : ↥J) := r i.val ω

theorem tests {J : Finset T} (hg : ∀ i ∈ J, Bounded (g i) ∧
    Measurable[MeasurableSpace.comap (r i) inferInstance] (g i)) :
    ∃ f : T → Y → ℝ, (∀ i, Bounded (f i)) ∧ (∀ i ∈ J, g i = f i ∘ r i) := by
  have h (i : T) : ∃ f : Y → ℝ, Bounded f ∧ (i ∈ J → g i = f ∘ r i) := by
    by_cases hi : i ∈ J
    · obtain ⟨f,hf,he⟩ := (hg i hi).1.through (hg i hi).2
      exact ⟨f,hf,fun _ => he⟩
    exact ⟨fun _ => 0,⟨measurable_const,fun _ => le_rfl,fun _ => zero_le_one⟩,
      fun h => (hi h).elim⟩
  choose f hf he using h
  exact ⟨f,hf,he⟩

omit [MeasurableSpace Y] in
theorem vector_mean (μ : Measure Ω) (r : T → Ω → Y)
    (f : T → Y → ℝ) (he : ∀ i ∈ J, g i = f i ∘ r i) :
    moment μ g J = ∫ x, ∏ i : ↥J, f i.val (vector r J x i) ∂μ := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  rw [reading,← prod_attach]
  exact prod_congr rfl (fun i _ => congrFun (he i.val i.property) x)

variable {I B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [MeasurableSpace B] [∀ i, MeasurableSpace (A i)]
    {σ : ProbabilityMeasure Σ₂} {u : Region L I r₀} {K : Ordered I A B} {π : Σ₂ → B}
    {ρ : Measure (B × (∀ i, A i))} {r' : T → B × (∀ i, A i) → Y}

theorem compared_of_vector (hσ : IsFreeBoundaryState betaChi σ)
    (h : u.Fits π K) (hρ : Sample σ π K ρ)
    (ha : (J : Set T).Pairwise L.apart)
    (hr : ∀ i ∈ J, ∀ h : Y → ℝ, Bounded h →
      Bounded (h ∘ r' i) ∧ u.Uses π i (h ∘ r' i))
    (hs : ∀ i ∈ J, ∀ h : Y → ℝ, Bounded h →
      (∫ x, h (r' i x) ∂ρ) ≤ (∫ x, h (r i x) ∂reference L μ ν i) + ε)
    (hp : ∀ f : (↥J → Y) → ℝ, Bounded f →
      (∫ x, f (vector r J x) ∂μ) ≤ exp (D*k) *
        (∫ x, f (vector r' J x) ∂ρ)^χ)
    (hg : ∀ i ∈ J, Bounded (g i) ∧
      Measurable[MeasurableSpace.comap (r i) inferInstance] (g i)) :
    Compared σ r₀ μ ν L D χ ε k J g := by
  obtain ⟨f,hf,he⟩ := tests hg
  let F (i : T) := f i ∘ r' i
  refine ⟨_,_,ρ,F,h.local_product hσ hρ ha
    (fun i hi => (hr i hi _ (hf i)).1) (fun i hi => (hr i hi _ (hf i)).2),?_,?_⟩
  · intro i hi
    rw [he i hi]
    exact ⟨(hr i hi _ (hf i)).1,hs i hi _ (hf i)⟩
  rw [vector_mean μ r f he,vector_mean _ r' f (g := F) (fun _ _ => rfl)]
  exact hp (fun y => ∏ i : ↥J, f i.val (y i))
    (bounded_reading (I := univ) (g := fun (i : ↥J) (y : ↥J → Y) => f i.val (y i)) (fun i _ =>
      ⟨(hf _).measurable.comp (measurable_pi_apply _),fun _ => (hf _).lower _,
        fun _ => (hf _).upper _⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
