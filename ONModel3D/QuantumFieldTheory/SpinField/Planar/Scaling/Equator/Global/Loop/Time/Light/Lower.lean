module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Strong
public import UniqueCFT.Entropy.Contact.Gain
public import UniqueCFT.Entropy.Kosaki.Finiteness
import Mathlib.Tactic.Linarith

/-! # Lower comparison for physical product tests

The test side can be a single matrix factor. A uniform bound is only
needed when establishing finiteness for the entire physical window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory Set
open UniqueCFT.Entropy
open Kosaki Mutual PulseWord.Algebra
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B P Q X : VonNeumannAlgebra H}
    {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] {y C : ℝ}

theorem Strong.lower (h : Strong l ρ Ω A B) (hp : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hf : FiniteInfo Ω A B) (hy : y < mutualInfo Ω A B) :
    ∀ᶠ i in l, y < info (ρ i) := by
  by_contra hn
  obtain ⟨v,hv,hi⟩ := h.extract (not_eventually.mp hn)
  have hp' := fun n => hp (v n)
  have ht' := fun n => ht (v n)
  have hd := product_tests hp' ht'
  have hl := hd.inner_integrand ((hi.comparison hp').le_liminf hp' ht')
  have hε : 0 < (mutualInfo Ω A B - y) / 2 := half_pos (sub_pos.mpr hy)
  obtain ⟨n,hn⟩ := (eventually_integral_ge_of_liminf hd.integrable hf hd.positive hl hε).exists
  change mutualInfo Ω A B - _ ≤ relativeEntropy _ _ at hn
  apply hv n
  rw [info_eq_relativeEntropy (hp' n) (ht' n)]
  linarith only [hn,hy]

theorem Strong.factor (h : Strong l ρ Ω A B) (hp : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hΩ : ‖Ω‖ = 1) (ha : Apart A B)
    (hx : Factor X) (hi : X ≤ A) (hy : y < mutualInfo Ω X B) :
    ∀ᶠ i in l, y < info (ρ i) :=
  (h.mono hi le_rfl).lower hp ht (hx.integrable hΩ (ha.mono hi le_rfl)) hy

theorem Strong.finite [l.NeBot] (h : Strong l ρ Ω A B) (hp : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hΩ : ‖Ω‖ = 1)
    (hc : ∀ᶠ i in l, info (ρ i) ≤ C) : FiniteInfo Ω A B := by
  obtain ⟨v,hv,hi⟩ := h.extract hc.frequently
  have hp' := fun n => hp (v n)
  have ht' := fun n => ht (v n)
  apply (product_tests hp' ht').integrableOn_limit
    ((integrand_continuous hΩ A B).aestronglyMeasurable measurableSet_Ioi)
    (fun _ hg => resolvent_lower hΩ A B hg) ((hi.comparison hp').le_liminf hp' ht') (C := C)
  exact .of_forall fun n => (info_eq_relativeEntropy (hp' n) (ht' n)).ge.trans (hv n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
