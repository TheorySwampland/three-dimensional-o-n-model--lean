module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Switch

/-! A single-copy separation bound suffices. The paired conditional
exchange uses the same real product law as the higher coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

open WordJet

namespace Reading

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} (V : Reading T) (p : Law Ω)

theorem shuffle_eq (i : ℕ) (x y : Ω) :
    V.shuffle p i x y = Shield.twin univ p.prob (V.old i) x y := by
  unfold shuffle Shield.twin Shield.kernel
  split
  · unfold Shield.mass collect
    rw [div_eq_mul_inv, mul_assoc, mul_comm (p.prob y)]
  · rw [mul_zero]

theorem sampled (i : ℕ) (φ : T.Key i → V.New i → ℝ) :
    ∑ x, p.prob x * φ (T.key i x) (V.joint i x) =
      Shield.total univ p.prob (V.old i) (fun x _ => φ (T.key i x) (V.joint i x)) := by
  refine sum_congr rfl fun x _ => ?_
  simp only [← V.shuffle_eq, ← sum_mul, V.shuffle_first]

theorem refreshed (i : ℕ) (φ : T.Key i → V.New i → ℝ) :
    ∑ x, p.prob x * V.conditional p i φ (T.key i x) =
      Shield.total univ p.prob (V.old i) (fun x y => φ (T.key i x) (V.joint i y)) := by
  refine sum_congr rfl fun x _ => ?_
  rw [V.shuffled]
  exact sum_congr rfl fun y _ => by rw [V.shuffle_eq]

/-- Swap the new symbol between two histories agreeing on the old local
record. Fresh samples use only this old record, not the whole prefix. -/
def Exchange (ε : ℝ) : Prop :=
  ∀ i < T.length, ∃ σ : Ω → Ω → Ω,
    (∀ x y, V.old i x = V.old i y → T.key i (σ x y) = T.key i x ∧
      V.joint i (σ x y) = V.joint i y) ∧
    Shield.mix univ p.prob (V.old i) σ ε

/-- One-copy distance to a product measure over the common base. The
product is specified by the exact exchange identity on its weights. -/
def Product (δ : ℝ) : Prop :=
  ∀ i < T.length, ∃ (σ : Ω → Ω → Ω) (r : Ω → ℝ),
    (∀ x y, V.old i x = V.old i y → T.key i (σ x y) = T.key i x ∧
      V.joint i (σ x y) = V.joint i y) ∧
    Shield.Switch univ (V.old i) σ ∧ Shield.Preserved univ (V.old i) σ r ∧
    (∀ x, 0 ≤ r x) ∧
    (∀ x, Shield.mass univ p.prob (V.old i) x = Shield.mass univ r (V.old i) x) ∧
    ∑ x, |p.prob x-r x| ≤ δ

variable {V p} {ε δ : ℝ}

theorem Product.exchange (h : V.Product p δ) : V.Exchange p (4*δ) := by
  intro i hi
  obtain ⟨σ,r,h₀,hσ,hr,hn,hm,hd⟩ := h i hi
  exact ⟨σ,h₀,hσ.mix hr (fun x _ => p.nonneg x) (fun x _ => hn x)
    (fun x _ => hm x) hd⟩

theorem Exchange.separated (h : V.Exchange p ε) : V.Separated p ε := by
  intro i hi φ hφ
  obtain ⟨σ,he,hm⟩ := h i hi
  have hx := hm 1 zero_le_one (fun x _ => φ (T.key i x) (V.joint i x))
    (fun x _ => hφ _ _)
  rw [one_mul] at hx
  rw [V.sampled,V.refreshed]
  refine le_trans (le_of_eq ?_) hx
  congr 2
  apply Shield.total_congr
  intro x _ y _ hu
  obtain ⟨h₁,h₂⟩ := he x y hu
  rw [h₁,h₂]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
