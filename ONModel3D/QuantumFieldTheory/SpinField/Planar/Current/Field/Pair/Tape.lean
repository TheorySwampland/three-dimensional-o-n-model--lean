module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergencePair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelSwitch
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Factorial

/-! A finite positive-field graph in two replicas. Having fixed the
ordinary and field edge multiplicities, the two systems of bits
describe respectively the sum and difference directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair

open StatisticalMechanics.PhaseDiagram XY XY.Current XY.Current.Label MeasureTheory
open scoped Classical

namespace Tape

variable {V E : Type}

abbrev Copy (n : E → ℕ) := Σ e, Fin (n e)

abbrev Bits (n : E → ℕ) := Copy n → Bool

def number (E : Type) : (Σ n : E → ℕ, Bits n × Bits n) ≃ (E → BondTape) where
  toFun t e := ⟨t.1 e,fun i => (t.2.1 ⟨e,i⟩,t.2.2 ⟨e,i⟩)⟩
  invFun u := ⟨fun e => (u e).1,fun i => ((u i.1).2 i.2).1,fun i => ((u i.1).2 i.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype E] [Fintype V]

def atom (q : E → Charge V) (A : E → ℝ) (n : E → ℕ) : ℝ :=
  XY.Current.weight (fun e => A e / 2) n / (partition q A 1 * partition q A 1)

theorem atom_nonneg (q : E → Charge V) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (n : E → ℕ) :
    0 ≤ atom q A n :=
  div_nonneg (weight_nonneg (fun _ => div_nonneg (hA _) zero_le_two) _)
    (mul_nonneg (partition_pos _ _ _).le (partition_pos _ _ _).le)

def selected (q : E → Charge V) (p r : Charge V) (u : E → BondTape) : Prop :=
  p * monomial (direction q) (readCounts .red u) = 1 ∧
  r * monomial (direction q) (readCounts .blue u) = 1

def numbered (q : E → Charge V) (A : E → ℝ) (p r : Charge V) (u : E → BondTape) : ℝ :=
  if selected q p r u then atom q A (fun e => (u e).1) else 0

theorem numbered_nonneg (q : E → Charge V) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    (p r : Charge V) (u : E → BondTape) : 0 ≤ numbered q A p r u :=
  ite_nonneg (atom_nonneg q hA _) le_rfl

theorem numbered_tag (q : E → Charge V) (A : E → ℝ) (p r : Charge V)
    (m n : Arrow E → ℕ) (t : ∀ e, Fibre (joint m n e)) :
    numbered q A p r (fun e => tag (t e)) =
      mass q A p m * mass q A r n * (independent (joint m n)).toMeasure.real {t} := by
  have ht (e) : (tag (t e)).1 = count m e + count n e := sum_joint m n e
  simp only [numbered,selected,atom,ht,readCounts_red_tag,readCounts_blue_tag,mass,sector]
  rw [div_mul_div_comm,div_mul_eq_mul_div]
  by_cases hm : p * monomial (direction q) m = 1
  · by_cases hn : r * monomial (direction q) n = 1
    · simp only [hm,hn,and_self,ite_true,pair_weight]
    · simp [hn]
  · simp [hm]

theorem sum_numbered_tag (q : E → Charge V) (A : E → ℝ) (p r : Charge V)
    (m n : Arrow E → ℕ) :
    (∑ t : ∀ e, Fibre (joint m n e), numbered q A p r (fun e => tag (t e))) =
      mass q A p m * mass q A r n := by
  simp only [numbered_tag,← Finset.mul_sum,sum_measureReal_singleton,Finset.coe_univ,
    probReal_univ,mul_one]

theorem hasSum_weighted (q : E → Charge V) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    (p r : Charge V) (w : (Arrow E → ℕ) → (Arrow E → ℕ) → ℝ)
    (hw : ∀ m n, 0 ≤ w m n) {C : ℝ}
    (h : HasSum (fun t : (Arrow E → ℕ) × (Arrow E → ℕ) =>
      mass q A p t.1 * mass q A r t.2 * w t.1 t.2) C) :
    HasSum (fun u : E → BondTape =>
      numbered q A p r u * w (readCounts .red u) (readCounts .blue u)) C := by
  let g (u : E → BondTape) := numbered q A p r u * w (readCounts .red u) (readCounts .blue u)
  let f := g ∘ tagEquiv E
  have hs (t : (Arrow E → ℕ) × (Arrow E → ℕ)) :
      HasSum (fun s => f ⟨t,s⟩) (mass q A p t.1 * mass q A r t.2 * w t.1 t.2) := by
    have ht := (hasSum_fintype (fun s : ∀ e, Fibre (joint t.1 t.2 e) =>
      numbered q A p r (fun e => tag (s e)))).mul_right (w t.1 t.2)
    rw [sum_numbered_tag] at ht
    exact ht.congr_fun (fun i => by
      change numbered q A p r (fun e => tag (i e)) *
        w (readCounts .red (fun e => tag (i e))) (readCounts .blue (fun e => tag (i e))) = _
      rw [readCounts_red_tag,readCounts_blue_tag])
  apply (tagEquiv E).hasSum_iff.mp
  apply h.sigma_of_hasSum hs
  refine (summable_sigma_of_nonneg (f := f) (fun _ => mul_nonneg
    (numbered_nonneg q hA p r _) (hw _ _))).mpr
      ⟨fun t => (hs t).summable,?_⟩
  exact h.summable.congr (fun t => (hs t).tsum_eq.symm)

theorem hasSum_numbered (q : E → Charge V) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    (p r : Charge V) : HasSum (numbered q A p r) (fourier q A p * fourier q A r) := by
  have h₁ := hasSum_mass q A p
  have h₂ := hasSum_mass q A r
  have h := h₁.mul h₂ (h₁.summable.mul_of_nonneg h₂.summable
    (mass_nonneg q hA p) (mass_nonneg q hA r))
  simpa only [mul_one] using hasSum_weighted q hA p r (fun _ _ => 1)
    (fun _ _ => zero_le_one) (by simpa only [mul_one] using h :
      HasSum (fun t : (Arrow E → ℕ) × (Arrow E → ℕ) => mass q A p t.1 * mass q A r t.2 * 1)
        (fourier q A p * fourier q A r))

end Tape
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair
end
