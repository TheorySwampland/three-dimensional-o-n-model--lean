module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two distant large readings with the same sign of their neighbourhood
sums are rare. The sum over a block that contains both is a reading of
the spins outside, and a rare event outside stays rare when the product
of the two inner readings is inserted. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (freeCube)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m L k : ℕ} {ε : ℝ}

/-- Rare events outside stay rare when an inner reading with bounded free
mean is inserted. The ratio of the boxes can depend on a subsequence. -/
@[expose] def Sealed (ν : ProbabilityMeasure Ω) : Prop := ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d : ℕ, 1 ≤ d ∧ ∀ X : ℕ → Ω → ℝ, (∀ i, Local (r (φ i)) (X i)) → (∀ i σ, 0 ≤ X i σ) →
    (∀ i, (∫ σ, X i σ ∂(freeCube (r (φ i))).toMeasure) ≤ 1) → ∀ E : ℕ → Set Ω, (∀ i, MeasurableSet (E i)) →
      (∀ i, DependsOn (fun σ => σ ∈ E i) (box (d*r (φ i)) : Set Site)ᶜ) →
      Tendsto (fun i => ν.toMeasure.real (E i)) atTop (𝓝 0) → Tendsto (fun i => ∫ σ in E i, X i σ ∂ν.toMeasure) atTop (𝓝 0)

theorem Local.shift {r q : ℕ} {X : Ω → ℝ} (h : Local r X) {a : Site} (ha : a ∈ box q) :
    Local (r+q) fun σ => X (StatisticalMechanics.shift a σ) := by
  refine ⟨⟨h.bounded.1.comp (continuous_shift _).measurable,h.bounded.2.imp fun K h σ => h _⟩,fun σ τ he => h.reads fun x hx => he _ ?_⟩
  refine mem_coe.mpr (mem_box_iff.mpr fun j => ?_)
  have h₁ := mem_box_iff.mp (mem_coe.mp hx) j
  have h₂ := mem_box_iff.mp ha j
  rw [Pi.add_apply]
  push_cast
  omega

theorem Local.mul {r : ℕ} {X Y : Ω → ℝ} (h : Local r X) (h' : Local r Y) : Local r fun σ => X σ * Y σ := by
  obtain ⟨A,hA⟩ := h.bounded.2
  obtain ⟨B,hB⟩ := h'.bounded.2
  exact ⟨⟨h.bounded.1.mul h'.bounded.1,A*B,fun σ => by
    rw [abs_mul]
    exact mul_le_mul (hA σ) (hB σ) (abs_nonneg _) ((abs_nonneg _).trans (hA σ))⟩,fun σ τ he => congrArg₂ (· * ·) (h.reads he) (h'.reads he)⟩

/-- Partner cell at an even distance along the last axis. -/
@[expose] def partner (A : ℕ) : Site := Pi.single 2 (2*(A:ℤ))

theorem partner_in (m A : ℕ) : cellAt m (partner A) ∈ box (2*A*(2*m+1)) := by
  refine mem_box_iff.mpr fun j => ?_
  rw [cellAt_apply]
  by_cases hj : j = 2
  · subst hj
    rw [partner,Pi.single_eq_same]
    push_cast
    constructor <;> nlinarith only [(by positivity : (0:ℤ) ≤ (2*m+1)*(2*A))]
  · rw [partner,Pi.single_eq_of_ne hj,mul_zero]
    constructor <;> push_cast <;> nlinarith only [(by positivity : (0:ℤ) ≤ (2*A)*(2*m+1))]

/-- First moments of the reading in the full state. -/
theorem level_first : ∃ C : ℝ, 0 < C ∧ ∀ (ν : ProbabilityMeasure Ω), IsFreeBoundaryState betaChi ν → ∀ (m k : ℕ), 1 ≤ k → ∀ (u : Site) (D : ℝ),
    0 < D → (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k → (∫ σ, |item ν m u σ| ∂ν.toMeasure) ≤ C*(2*D) := by
  obtain ⟨C,hC,h⟩ := product_state
  refine ⟨C,hC,fun ν hν m k hk u D hD hm => ?_⟩
  have hl : Local (32*(2*m+1)) (level ν m) := (level_local ν m).mono (Nat.mul_le_mul_right (2*m+1) (show 5 ≤ 32 by norm_num))
  have h₁ := h ν hν 1 (32*(2*m+1)) (by omega) (fun _ => cellAt m u) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => level ν m) (fun _ => hl)
  simp only [Fin.prod_univ_one,pow_one] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hi := local_integrable (level_power ν m k) (freeCube (32*(2*m+1)))
  have h₂ (σ : Ω) : |level ν m σ| ≤ D + D * (D^k)⁻¹ * |level ν m σ|^k := by
    rcases le_total |level ν m σ| D with h | h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · have h₃ : |level ν m σ|/D ≤ (|level ν m σ|/D)^k := le_self_pow₀ ((one_le_div hD).mpr h) (by omega)
      have h₄ : D * (|level ν m σ|/D)^k = D * (D^k)⁻¹ * |level ν m σ|^k := by rw [div_pow]; ring
      have h₅ := mul_le_mul_of_nonneg_left h₃ hD.le
      rw [mul_div_cancel₀ _ hD.ne',h₄] at h₅
      linarith only [h₅,hD]
  refine (integral_mono (local_integrable hl _).abs ((integrable_const D).add (hi.const_mul _)) h₂).trans ?_
  rw [integral_add' (integrable_const D) (hi.const_mul _),integral_const,probReal_univ,one_smul,integral_const_mul]
  have h₆ := mul_le_mul_of_nonneg_left hm (show 0 ≤ D * (D^k)⁻¹ by positivity)
  rw [inv_mul_cancel_right₀ (by positivity : D^k ≠ 0)] at h₆
  linarith only [h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
