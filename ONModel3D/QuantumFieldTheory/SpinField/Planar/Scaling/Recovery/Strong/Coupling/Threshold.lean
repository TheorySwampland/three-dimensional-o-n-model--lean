module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! For a finite number of real threshold tests, every subsequence
has a further subsequence with eventually identical bits almost
surely. Only the one-dimensional readings need converge in measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Coupling

open Critical Filter MeasureTheory
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {F : ℕ → Ξ → Field 2} {G : Ξ → Field 2} {μ : FieldLaw 2} {b : ℕ → Cut}

theorem avoids (hG : Measurable G) (hlaw : ρ.map G = μ.toMeasure)
    (hb : Generates μ b) (i : ℕ) :
    ∀ᵐ ξ ∂ρ, G ξ (b i).test ≠ (b i).level := by
  have h : ∀ᵐ ω ∂ρ.map G, ω (b i).test ≠ (b i).level := by
    rw [hlaw,ae_iff]
    simpa only [not_not] using (hb.1 i).2
  exact ae_of_ae_map hG.aemeasurable h

theorem bit {i : ℕ} {ω : Field 2} {X : ℕ → Field 2}
    (h : ω (b i).test ≠ (b i).level)
    (ht : Tendsto (fun n => X n (b i).test) atTop (𝓝 (ω (b i).test))) :
    ∀ᶠ n in atTop, bits b (X n) i = bits b ω i := by
  rcases h.lt_or_gt with h|h
  · filter_upwards [ht.eventually_lt_const h] with n hn
    simp [bits,h,hn]
  filter_upwards [ht.eventually_const_lt h] with n hn
  simp [bits,h.not_gt,hn.not_gt]

theorem extract (hG : Measurable G) (hlaw : ρ.map G = μ.toMeasure)
    (hb : Generates μ b)
    (ht : ∀ i, TendstoInMeasure ρ (fun n ξ => F n ξ (b i).test)
      atTop (fun ξ => G ξ (b i).test)) (j : ℕ) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      ∀ᵐ ξ ∂ρ, ∀ᶠ n in atTop, ∀ i < j, bits b (F (v n) ξ) i = bits b (G ξ) i := by
  induction j with
  | zero =>
    exact ⟨id,strictMono_id,ae_of_all _ fun _ => Eventually.of_forall
      fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ j ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    obtain ⟨v,hv,hv'⟩ := ((ht j).comp hu.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨u ∘ v,hu.comp hv,?_⟩
    filter_upwards [hu',hv',avoids hG hlaw hb j] with ξ hξ hξ' havoid
    have hj : ∀ᶠ n in atTop, bits b (F ((u ∘ v) n) ξ) j = bits b (G ξ) j :=
      bit (X := fun n => F ((u ∘ v) n) ξ) havoid hξ'
    filter_upwards [hv.tendsto_atTop.eventually hξ,hj] with n hn hn' i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h|h
    · exact h.symm ▸ hn'
    exact hn i h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Coupling
