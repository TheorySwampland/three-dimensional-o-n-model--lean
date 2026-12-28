module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # Joint densities at physical gaps

Both the density and the alphabet exist for all sufficiently large
mesh indices. The same moment bound works for any choice of a
joint density on the observed spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance

open Critical Scaling MeasureTheory Filter
open Cell (Row read mean information)
open Strong.Mesh (field)
local notation "Ω" => SpinConfiguration 2

open Block.Compact (Joint Approx)
open Variation (project table)
open NonGaussian (betaChi)
open QFTInfra.Foundation

variable {A B : ℕ → Set Site} {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {b c : ℕ → Cut}
    {K : ℕ → Ω × Ω → ℝ}

open Block.Compact (Moment)

theorem Gap.densities (h : Gap A B) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ → Ω × Ω → ℝ, ∀ᶠ i in atTop,
      Joint ν.toMeasure (information (A i)) (information (B i)) (K i) ∧
      Moment ν.toMeasure (K i) C := by
  classical
  obtain ⟨M,n,hn⟩ := h
  obtain ⟨C,hC,ht⟩ := Compact.uniform hν Current.bounded_twist M
  obtain ⟨_,h₁⟩ := ht 1 one_pos
  have h₂ : ∀ᶠ i in atTop, ∃ k, Joint ν.toMeasure (information (A i)) (information (B i)) k ∧
      Moment ν.toMeasure k C := by
    filter_upwards [hn] with i hi
    obtain ⟨⟨k,hk⟩,hw⟩ := h₁ (n i) hi.1 (A i) (B i) hi.2.1 hi.2.2
    exact ⟨k,hk,(hw k hk).1⟩
  let P (i : ℕ) (k : Ω × Ω → ℝ) := Joint ν.toMeasure (information (A i)) (information (B i)) k ∧
    Moment ν.toMeasure k C
  let K (i : ℕ) := if t : ∃ k, P i k then t.choose else 0
  refine ⟨C,hC,K,?_⟩
  filter_upwards [h₂] with i hi
  change P i (K i)
  rw [show K i = hi.choose from dite_eq_left hi]
  exact hi.choose_spec

theorem Gap.approx (h : Gap A B) (hν : IsFreeBoundaryState betaChi ν)
    (hk : ∀ᶠ i in atTop, Joint ν.toMeasure (information (A i)) (information (B i)) (K i)) :
    ∀ δ > 0, ∃ N : ℕ, ∀ᶠ i in atTop, Approx ν.toMeasure (information (B i)) (K i) N δ := by
  obtain ⟨M,n,hn⟩ := h
  obtain ⟨_,_,ht⟩ := Compact.uniform hν Current.bounded_twist M
  intro δ hδ
  obtain ⟨N,hN⟩ := ht δ hδ
  refine ⟨N,?_⟩
  filter_upwards [hn,hk] with i hi hki
  exact ((hN (n i) hi.1 (A i) (B i) hi.2.1 hi.2.2).2 (K i) hki).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance
end
