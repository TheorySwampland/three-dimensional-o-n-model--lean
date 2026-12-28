module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Finite
import Mathlib.Tactic.Abel

/-! Double-angle Gram positivity for the signed tests in
`heated/local.md` (6). Multiplying an outer sine and a bond sine
amounts to subtracting two real character tests. The remaining shift
is a square, so every entry is a product of ordinary Fourier readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY DotKernel ReflectionKernel

variable {I E J : Type}

/-- Real part of a product of two cosines. -/
def pair (w : Charge I → ℝ) (p r : Charge I) : ℝ := (w (p*r) + w (p/r))/2

/-- Oriented entry. The thermal difference acts on the two ordinary
charges `s/t` and `s*t*p`, where `p` is the outer magnetic word. -/
def entry (w : Charge I → ℝ) (p r s t : Charge I) : ℝ :=
  w (s/t) * pair w (s*t*p) r - pair w (s/t) r * w (s*t*p)

/-- Positivity for any finite real combination, with the same signed
combination in both copies. -/
def Positive (w : Charge I → ℝ) (p r : Charge I) : Prop :=
  ∀ {J : Type} [Fintype J] (s : J → Charge I) (c : J → ℝ),
    0 ≤ ∑ i, c i * ∑ j, c j * entry w p r (s i) (s j)

section

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

private abbrev Dual (X : Type) [TopologicalSpace X] [CompactSpace X] :=
  C(X, ℝ) →L[ℝ] ℝ

private def pull (K : C(X,C(X,ℝ))) : Dual X →ₗ[ℝ] C(X,ℝ) where
  toFun M := ContinuousLinearMap.compLeftContinuous ℝ X M K
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

private def gramForm (K : C(X,C(X,ℝ))) : Dual X →ₗ[ℝ] Dual X →ₗ[ℝ] ℝ where
  toFun L := L.toLinearMap.comp (pull K)
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

end

variable [Fintype I] [Fintype E] {q : E → Charge I} {A : E → ℝ}

private def read (s : Charge I) : Dual (I → Circle) :=
  functional (product I) (realTest s 1) (ContinuousMap.id _)

private def difference (p r s : Charge I) : Dual (I → Circle) :=
  read (s^2 * (p/r)) - read (s^2 * (p*r))

private theorem shifted (ha : ∀ e, 0 ≤ A e) (s t u v : Charge I) :
    gramForm (exponential 1 (feature q A A 1))
      (read (s^2 * (u*v))) (read (t^2 * (v/u))) =
      coefficient q A (s/t*u) * coefficient q A (s*t*v) := by
  have h₁ : s^2 * (u*v) = s/t*u * (s*t*v) := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have h₂ : t^2 * (v/u) = s*t*v / (s/t*u) := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  rw [h₁, h₂]
  exact (pairing_functional (product I) 1 (feature q A A 1)
    (realTest _ 1) (realTest _ 1) (ContinuousMap.id _) (ContinuousMap.id _)).trans
      (gram_entry q ha _ _)

private theorem entry_eq (ha : ∀ e, 0 ≤ A e) (p r s t : Charge I) :
    gramForm (exponential 1 (feature q A A 1)) (difference p r s) (difference p r t) =
      (2 * partition q A 1 ^ 2) * entry (XY.fourier q A) p r s t := by
  have h₁ := shifted (q := q) ha s t 1 (p/r)
  have h₂ := shifted (q := q) ha s t r⁻¹ p
  have h₃ := shifted (q := q) ha s t r p
  have h₄ := shifted (q := q) ha s t 1 (p*r)
  simp only [one_mul, div_one, mul_one] at h₁ h₄
  rw [← mul_div_assoc (s*t) p r] at h₁
  rw [mul_comm r⁻¹, ← div_eq_mul_inv, div_inv_eq_mul, ← div_eq_mul_inv] at h₂
  rw [mul_comm r p] at h₃
  simp only [difference, map_sub, LinearMap.sub_apply, h₁, h₂, h₃, h₄]
  have hz := (partition_pos q A 1).ne'
  unfold entry pair XY.fourier
  rw [mul_assoc (s*t) p r]
  field_simp
  ring

/-- Finite-volume positivity for arbitrary charge words, including
overlapping labels and signed coefficients. -/
theorem positive (ha : ∀ e, 0 ≤ A e) (p r : Charge I) :
    Positive (XY.fourier q A) p r := by
  intro J _ s c
  let K := exponential 1 (feature q A A 1)
  let L := ∑ i, c i • difference p r (s i)
  have hp : 0 ≤ gramForm K L L := ReflectionKernel.nonneg zero_le_one (feature q A A 1) L
  simp only [K, L, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, entry_eq ha] at hp
  have hz := partition_pos q A 1
  refine nonneg_of_mul_nonneg_right (a := 2 * partition q A 1 ^ 2) ?_ (by positivity)
  simp only [Finset.mul_sum]
  simp only [Finset.mul_sum] at hp
  rw [Finset.sum_comm] at hp
  exact hp.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle
