module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Diagonal

/-! Control the two words used by reflected Cauchy–Schwarz. The same separation applies to pairs straddling a mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word

open Filter MeasureTheory ProbabilityTheory Threshold Dipole
open StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 Normal shift)
open scoped ComplexConjugate Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q : ι → Label} {s : κ → Label} {x : ι → Site} {y : κ → Site} {R v : ℕ}
    {n : Normal} {d : ℤ} {C t η : ℝ}

omit [Fintype ι] in
theorem diagonal_gap (hx : Scale.Gap x t)
    (h : ∀ i, (d:ℝ)+t ≤ n.ht (x i)) :
    Scale.Gap (Sum.elim x (n.mirror d ∘ x)) t := by
  have he (i j : ι) : t ≤ dist (x i) (n.mirror d (x j)) := by
    have h₁ := n.ht_bound (x i) (n.mirror d (x j))
    rw [n.ht_mirror] at h₁
    push_cast at h₁
    have h₂ := (abs_le.mp h₁).2
    linarith only [h₂,h i,h j]
  rintro (i|i) (j|j) hij
  · exact hx i j fun e => hij (e ▸ rfl)
  · exact he i j
  · exact (he j i).trans_eq (dist_comm ..)
  exact (hx i j fun e => hij (e ▸ rfl)).trans_eq ((n.mirror_isometry d).dist_eq _ _).symm

def price (C η t : ℝ) (q : ι → Label) :=
  let B := C * (((Fintype.card (ι ⊕ ι):ℝ) + 1) / t)^(Long.Profile.gain η)
  scale (Sum.elim q (Label.flip ∘ q)) (Real.sqrt B) B

def Ready (ν : ProbabilityMeasure (SpinConfiguration 2)) (C η t : ℝ) (q : ι → Label) (v : ℕ) :=
  ∀ (n : Normal) (d : ℤ) (x : ι → Site), Scale.Gap x (t*(2:ℝ)^v) →
    (∀ i, (d:ℝ)+t*(2:ℝ)^v ≤ n.ht (x i)) →
      diagonal ν (2^v) n d q x ≤ price C η t q

theorem ready_on {Q : ℕ → Prop} (hc : Scale.Restricted ν η C Q) (ht : 0 < t) (ht' : t ≤ 1)
    (q : ι → Label) :
    ∀ᶠ v : ℕ in atTop, Q v → Ready ν C η t q v := by
  filter_upwards [hc.separated (ι := ι ⊕ ι) ht ht'] with v hv hs n d x hx hh
  exact hv hs _ (diagonal_gap hx hh) _

theorem ready (hc : Scale.Control ν η C) (ht : 0 < t) (ht' : t ≤ 1)
    (q : ι → Label) :
    ∀ᶠ v : ℕ in atTop, Long.Profile.Selected ν η v → Ready ν C η t q v :=
  ready_on (Q := Long.Profile.Selected ν η) hc ht ht' q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word
end
