module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Moment
import Mathlib.Tactic.Positivity

/-! Transfer an arbitrary finite moment estimate from all nonempty
deletions to the original posterior. No union bound over observations
is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset PowerSeries UniqueCFT.Report
open Meet.Reading.Orbit.Insertion (Degree)
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {X I J U : Type} [Fintype X] {p : Law X} {n k : ℕ} {ε : ℝ}

theorem restore {S : Finset J} {g : Finset J → X → ℝ}
    (hd : Degree n g) (hs : n < S.card) (hk : 0 < k) (hε : 0 ≤ ε)
    (he : ∀ R ⊆ S, R.Nonempty → Moment p k ε (g R)) :
    Moment p k (2^S.card*ε) (g ∅) := by
  have hg := hd.alternating S hs
  rw [← add_sum_erase _ _ (show (∅ : Finset J) ∈ S.powerset from
    mem_powerset.mpr (empty_subset _)),card_empty,pow_zero,one_smul] at hg
  let G := fun R : Finset J => -(((-1:ℤ)^R.card) • g R)
  have h₁ (R : Finset J) (hR : R ∈ S.powerset.erase ∅) : Moment p k ε (G R) := by
    obtain ⟨hn,ht⟩ := mem_erase.mp hR
    refine (he R (mem_powerset.mp ht) (ne_empty_iff_nonempty.mp hn)).dom ?_
    intro x
    simp [G,zsmul_eq_mul,abs_mul,abs_pow]
  have h₂ := Moment.sum _ hk hε h₁
  rw [eq_neg_of_add_eq_zero_left hg,← sum_neg_distrib]
  have h₃ : ∑ R ∈ S.powerset.erase ∅, G R =
      fun x => ∑ R ∈ S.powerset.erase ∅, G R x := by
    funext x
    rw [Finset.sum_apply]
  change Moment p k _ (∑ R ∈ S.powerset.erase ∅, G R)
  rw [h₃]
  refine h₂.mono (mul_le_mul_of_nonneg_right ?_ hε)
  exact_mod_cast (card_le_card (erase_subset (∅ : Finset J) S.powerset)).trans_eq (card_powerset S)

theorem compare {S : Finset J} (u : X → I) (v : X → U)
    {E F : Finset J → X → ℝ} (f g : X → ℝ)
    (ha : Degree 1 E) (hb : Degree 1 F) (hs : n < S.card) (hk : 0 < k) (hε : 0 ≤ ε)
    (he : ∀ R ⊆ S, R.Nonempty → Moment p k ε
      (response p u n (E R) f - response p v n (F R) g)) :
    Moment p k (2^S.card*ε) (response p u n (E ∅) f - response p v n (F ∅) g) :=
  restore ((response_degree p u ha f n).sub (response_degree p v hb g n)) hs hk hε he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
end
