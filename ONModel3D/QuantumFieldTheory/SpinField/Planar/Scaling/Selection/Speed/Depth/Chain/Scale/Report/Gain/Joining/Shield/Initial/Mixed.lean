module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Batch

/-! One majority of a batch is tested on one unweighted replica.
For tasks below the tilt this is the original unweighted table.
For the other tasks use a separate comparison on the single box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open Raw (Tilt Weight Probe Evidence)
open Real (exp)

variable {T I Y : Type} {A : I → Type} {L : Layout T} {r₀ : ℕ}
    {Λ : Finset Site} {u : Region L I r₀}
    [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {a b θ D χ ε : ℝ}
    {w : Weight Λ ((i : I) → A i)} [IsProbabilityMeasure w.law]
    {t : Tilt (Pattern 2 Λ × ((i : I) → A i)) a b}
    {σ : ProbabilityMeasure (SpinConfiguration 2)}
    {P : T → Probe Λ ((i : I) → A i)} {C : T → Finset (Finset T)}
    {r : T → ((i : I) → A i) → Y}

structure Replica (u : Region L I r₀) (σ : ProbabilityMeasure (SpinConfiguration 2))
    (w : Weight Λ ((i : I) → A i)) [IsProbabilityMeasure w.law]
    (t : Tilt (Pattern 2 Λ × ((i : I) → A i)) a b)
    (r : T → ((i : I) → A i) → Y) (J : Finset T) (k : ℕ) (D χ ε : ℝ) where
  tree : Ordered I A (Pattern 2 Λ)
  fits : u.Fits (read Λ) tree
  measurable : ∀ i w, Measurable fun η => (tree.kernel i η w).mass (w i)
  below : ∀ i ∈ J, L.pivot ≤ L.level i → Raw.trial σ tree.law = w.law
  above : ∀ i ∈ J, L.level i < L.pivot →
    ∃ h : Comparison w t (Raw.trial σ tree.law)
      (privateReport Λ r i) (privateReport Λ r i) χ, h.error ≤ ε
  batch : Comparison w t (Raw.trial σ tree.law)
    (vector (privateReport Λ r) J) (vector (privateReport Λ r) J) χ
  price : batch.total ≤ exp (D*k)

def Copies (u : Region L I r₀) (σ : ProbabilityMeasure (SpinConfiguration 2))
    (w : Weight Λ ((i : I) → A i)) [IsProbabilityMeasure w.law]
    (t : Tilt (Pattern 2 Λ × ((i : I) → A i)) a b)
    (r : T → ((i : I) → A i) → Y) (D χ ε : ℝ) (Q : T → Prop) : Prop :=
  ∀ {b S}, Batch L b S → ∀ J : Finset T, J ⊆ S → (∀ i ∈ J, Q i) →
    (∀ i ∈ J, L.level i ≤ L.last) → S.card ≤ 2*J.card → S.Nonempty →
      Nonempty (Replica u σ w t r J S.card D χ ε)

theorem Copies.grouped {Q : T → Prop} (h : Copies u σ w t r D χ ε Q)
    (hσ : IsFreeBoundaryState betaChi σ) (he : 0 ≤ ε) (hχ : 0 ≤ χ) (hu : χ ≤ 1)
    (hf : ∀ i, L.level i ≤ L.last → (P i).fixed = Evidence.record (r i))
    (hr : ∀ i, L.level i ≤ L.last → u.Sees i (P i).fixed) :
    Grouped σ r₀ (t.weight w).law w.law L (Raw.survey P θ C) D χ ε Q := by
  have hm (i : T) : Measurable (privateReport Λ r i) :=
    (measurable_of_finite (r i)).comp measurable_snd
  intro b' S' hb'
  refine grouped_raw (Q := Q) (θ := θ) (C := C) hσ hf hr ?_ hb'
  intro b S hs J hj hq hi hc hn
  obtain ⟨B⟩ := h hs J hj hq hi hc hn
  refine ⟨B.tree,B.fits,B.measurable,?_,?_⟩
  · intro i hx f hb
    by_cases h : L.level i < L.pivot
    · rw [Frontier.reference,ite_eq_left h]
      obtain ⟨A,hA⟩ := B.above i hx h
      exact (A.close hχ (hm i) f hb).trans (add_le_add le_rfl hA)
    rw [Frontier.reference,ite_eq_right h,B.below i hx (not_lt.mp h)]
    exact le_add_of_nonneg_right he
  intro f hb
  have hv : Measurable (vector (privateReport Λ r) J) :=
    Measurable.of_eval fun i => hm i.val
  exact (B.batch.powered hu hv f hb).trans (mul_le_mul_of_nonneg_right B.price
    (Real.rpow_nonneg (integral_nonneg fun _ => hb.lower _) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
