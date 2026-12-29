module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Block.Exchange
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Block.Exchange

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory Set
open scoped Classical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- Almost every pair with the same vector of labels agrees on support membership. -/
theorem block_pair (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (ℓ : ι → X → ℕ) (hℓ : ∀ i, Measurable (ℓ i)) {S : Set (ι → X)} (hS : MeasurableSet S)
    (h : ∀ i : ι, let I : Set ι := {i}
      ∀ᵐ b ∂Measure.pi (fun j : ↥(Iᶜ) => P j.val),
        ∃ n : ℕ, ∀ᵐ a ∂Measure.pi (fun j : I => P j.val),
          combine I a b ∈ S ↔ ℓ i (a ⟨i, by simp [I]⟩) = n) :
    ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      (fun i => ℓ i (y i)) = (fun i => ℓ i (x i)) → (x ∈ S ↔ y ∈ S) := by
  classical
  have heach : ∀ᵐ z ∂Measure.pi (fun i => (P i).prod (P i)),
      ∀ (J : Finset ι) (i : ι), i ∉ J → ℓ i (z i).2 = ℓ i (z i).1 →
        (mixed J z ∈ S ↔ mixed (insert i J) z ∈ S) := by
    refine ae_all_iff.2 fun J => ae_all_iff.2 fun i => ?_
    by_cases hi : i ∈ J
    · exact Filter.Eventually.of_forall fun _ hn => (hn hi).elim
    · exact (block_exchange P ℓ hℓ hS J i hi (h i)).mono fun _ hx _ => hx
  have hmix : ∀ᵐ z ∂Measure.pi (fun i => (P i).prod (P i)),
      (fun i => ℓ i (z i).2) = (fun i => ℓ i (z i).1) →
        ((fun i => (z i).1) ∈ S ↔ (fun i => (z i).2) ∈ S) := by
    filter_upwards [heach] with z hz heq
    have hsteps (J : Finset ι) : mixed ∅ z ∈ S ↔ mixed J z ∈ S := by
      induction J using Finset.induction_on with
      | empty => rfl
      | @insert i J hi ih => exact ih.trans (hz J i hi (congrFun heq i))
    have hfirst : mixed ∅ z = fun i => (z i).1 := by
      funext i
      unfold mixed
      simp
    have hsecond : mixed Finset.univ z = fun i => (z i).2 := by
      funext i
      unfold mixed
      simp
    rw [← hfirst, ← hsecond]
    exact hsteps Finset.univ
  let e := MeasurableEquiv.arrowProdEquivProdArrow X X ι
  have hp := MeasurePreserving.symm e (measurePreserving_arrowProdEquivProdArrow X X ι P P)
  exact Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.tendsto_ae.eventually hmix)

private theorem positive_block_of_pair {Y K : Type*} [MeasurableSpace Y] [Countable K]
    (μ : Measure Y) (code : Y → K) {S : Set Y}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, code y = code x → (x ∈ S ↔ y ∈ S)) :
    ∀ᵐ x ∂μ, x ∈ S ↔ 0 < μ {y | y ∈ S ∧ code y = code x} := by
  classical
  have hzero : ∀ᵐ x ∂μ, ∀ k : K,
      μ {y | y ∈ S ∧ code y = k} = 0 → ¬ (x ∈ S ∧ code x = k) := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : μ {y | y ∈ S ∧ code y = k} = 0
    · exact (measure_eq_zero_iff_ae_notMem.1 hk).mono fun _ hx _ => hx
    · exact Filter.Eventually.of_forall fun _ hm => (hk hm).elim
  filter_upwards [h, hzero] with x hx hz
  constructor
  · intro hS
    exact bot_lt_iff_ne_bot.mpr fun he => hz (code x) he ⟨hS, rfl⟩
  · intro hpos
    by_contra hS
    have hnull : ∀ᵐ y ∂μ, y ∉ {y | y ∈ S ∧ code y = code x} :=
      hx.mono fun y hy hy' => hS ((hy hy'.2).mpr hy'.1)
    exact (ne_of_gt hpos) (measure_eq_zero_iff_ae_notMem.2 hnull)

/-- The event is, almost everywhere, the union of the label blocks on which it has
positive measure. -/
theorem block (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (ℓ : ι → X → ℕ) (hℓ : ∀ i, Measurable (ℓ i)) {S : Set (ι → X)} (hS : MeasurableSet S)
    (h : ∀ i : ι, let I : Set ι := {i}
      ∀ᵐ b ∂Measure.pi (fun j : ↥(Iᶜ) => P j.val),
        ∃ n : ℕ, ∀ᵐ a ∂Measure.pi (fun j : I => P j.val),
          combine I a b ∈ S ↔ ℓ i (a ⟨i, by simp [I]⟩) = n) :
    ∀ᵐ x ∂Measure.pi P, x ∈ S ↔ 0 < Measure.pi P
      {y | y ∈ S ∧ (fun i => ℓ i (y i)) = (fun i => ℓ i (x i))} :=
  positive_block_of_pair (Measure.pi P) (fun x i => ℓ i (x i)) (block_pair P ℓ hℓ hS h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
