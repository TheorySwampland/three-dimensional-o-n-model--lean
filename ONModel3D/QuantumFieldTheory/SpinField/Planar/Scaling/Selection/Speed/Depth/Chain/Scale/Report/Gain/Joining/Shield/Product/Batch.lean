module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Pins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Probe

/-! All probes of a batch can be read on the same private history.
Their report functions are fitted only once. Use the same finite
maps on the reference history, which may have different kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open Raw (Probe Evidence)
open Real (exp)

variable {T I Y : Type} {A : I → Type} {L : Layout T} {r₀ : ℕ}
    {Λ : Finset Site} {u : Region L I r₀}
    [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {K : Ordered I A (Pattern 2 Λ)}
    {σ : ProbabilityMeasure (SpinConfiguration 2)}
    {P : T → Probe Λ ((i : I) → A i)} {θ ε D χ : ℝ} {C : T → Finset (Finset T)}
    {μ ν : Measure (Pattern 2 Λ × ((i : I) → A i))}
    {r : T → ((i : I) → A i) → Y} {J : Finset T} {k : ℕ}

def privateReport (Λ : Finset Site) (r : T → ((i : I) → A i) → Y)
    (i : T) (x : Pattern 2 Λ × ((i : I) → A i)) := r i x.2

theorem Region.Fits.compared (h : u.Fits (read Λ) K)
    (hσ : IsFreeBoundaryState betaChi σ)
    (hk : ∀ i w, Measurable fun η => (K.kernel i η w).mass (w i))
    (ha : (J : Set T).Pairwise L.apart)
    (hf : ∀ i ∈ J, (P i).fixed = Evidence.record (r i))
    (hr : ∀ i ∈ J, u.Sees i (P i).fixed)
    (hs : ∀ i ∈ J, ∀ f : Y → ℝ, Bounded f →
      (∫ x, f (r i x.2) ∂Raw.trial σ K.law) ≤ (∫ x, f (r i x.2) ∂reference L μ ν i) + ε)
    (hp : ∀ f : (↥J → Y) → ℝ, Bounded f →
      (∫ x, f (vector (privateReport Λ r) J x) ∂μ) ≤ exp (D*k) *
        (∫ x, f (vector (privateReport Λ r) J x) ∂Raw.trial σ K.law)^χ)
    (g : T → Pattern 2 Λ × ((i : I) → A i) → ℝ)
    (hg : ∀ i ∈ J, Bounded (g i) ∧ L.level i ≤ L.last ∧ (Raw.survey P θ C).report i (g i)) :
    Compared σ r₀ μ ν L D χ ε k J g := by
  refine compared_of_vector (r := privateReport Λ r) (r' := privateReport Λ r)
    hσ h (Raw.sample hσ hk).1 ha ?_ hs hp (fun i hi =>
      ⟨(hg i hi).1,report_measurable (hf i hi) (hg i hi).2.2⟩)
  intro i hi f hb
  refine ⟨⟨hb.measurable.comp ((measurable_of_finite (r i)).comp measurable_snd),
    fun _ => hb.lower _,fun _ => hb.upper _⟩,(hr i hi).reading ?_⟩
  intro x y hx
  rw [hf i hi] at hx
  exact congrArg f (Eq.symm hx.atom)

theorem grouped_raw {Q : T → Prop}
    (hσ : IsFreeBoundaryState betaChi σ)
    (hf : ∀ i, L.level i ≤ L.last → (P i).fixed = Evidence.record (r i))
    (hr : ∀ i, L.level i ≤ L.last → u.Sees i (P i).fixed)
    (hm : ∀ {b S}, Batch L b S → ∀ J : Finset T, J ⊆ S → (∀ i ∈ J, Q i) →
      (∀ i ∈ J, L.level i ≤ L.last) → S.card ≤ 2*J.card → S.Nonempty →
      ∃ K : Ordered I A (Pattern 2 Λ), u.Fits (read Λ) K ∧
        (∀ i w, Measurable fun η => (K.kernel i η w).mass (w i)) ∧
        (∀ i ∈ J, ∀ f : Y → ℝ, Bounded f →
          (∫ x, f (r i x.2) ∂Raw.trial σ K.law) ≤ (∫ x, f (r i x.2) ∂reference L μ ν i) + ε) ∧
        (∀ f : (↥J → Y) → ℝ, Bounded f →
          (∫ x, f (vector (privateReport Λ r) J x) ∂μ) ≤ exp (D*S.card) *
            (∫ x, f (vector (privateReport Λ r) J x) ∂Raw.trial σ K.law)^χ)) :
    Grouped σ r₀ μ ν L (Raw.survey P θ C) D χ ε Q := by
  intro b S hs J hj hq hc hn g hg
  obtain ⟨K,h,hk,hs',hp⟩ := hm hs J hj hq (fun i hi => (hg i hi).2.1) hc hn
  exact h.compared hσ hk (hs.split.mono hj) (fun i hi => hf i (hg i hi).2.1)
    (fun i hi => hr i (hg i hi).2.1) hs' hp g hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
