module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Channel
public import Mathlib.Analysis.Complex.Exponential

/-! Finite Fourier readings of a real probability table and their
first-order factorization over the input sites of one channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open UniqueCFT.Report (Law)
open scoped Classical

variable {I A : Type} [Fintype I] [Fintype A] {b : ℕ}

def Trig (f : (I → ℝ) → ℝ) : Prop :=
  ∃ (Θ : Type) (_ : Fintype Θ) (a : Θ → ℂ) (w : Θ → I → ℝ),
    ∀ x, Complex.ofReal (f x) =
      ∑ θ, a θ * Complex.exp (Complex.I * Complex.ofReal (∑ i, w θ i * x i))

def Trigonometric (T : (I → ℝ) → Law A) : Prop :=
  ∀ c, Trig (fun x => (T x).mass c)

def Expansion (K : Reference.Channel b A) (mark : Fin 2 → A → ℝ) (Δ C u : ℝ) : Prop :=
  let κ := (b : ℝ) ^ (Δ - 3)
  ∃ (Θ : Type) (_ : Fintype Θ) (o : Θ) (a : A → Θ → ℂ)
    (v : Θ → ↥K.cell → Fin 2 → ℂ) (r : Θ → ↥K.cell → A → ℂ),
    (∀ c, ∑ θ, ‖a c θ‖ ≤ C) ∧
    (∀ θ, ∑ c, a c θ = if θ = o then 1 else 0) ∧
    (∀ i, v o i = 0 ∧ r o i = 0) ∧
    (∀ θ i j, ‖v θ i j‖ ≤ C) ∧
    (∀ θ i c, ‖r θ i c‖ ≤ C * κ^2) ∧
    (∀ θ i, (∃ j, u * b < |((i.val j : ℤ) : ℝ)|) → v θ i = 0 ∧ r θ i = 0) ∧
    ∀ y c, Complex.ofReal ((K.rule y).mass c) =
      ∑ θ, a c θ * ∏ i, (1 + κ * (∑ j, v θ i j * mark j (y i)) + r θ i (y i))

/-- Center the Fourier terms against a fixed output letter. Each
individual nonconstant term then has total mass zero. -/
theorem Trigonometric.common {T : (I → ℝ) → Law A} (h : Trigonometric T) :
    ∃ (Θ : Type) (_ : Fintype Θ) (o : Θ) (a : A → Θ → ℂ) (w : Θ → I → ℝ),
      w o = 0 ∧ (∀ θ, ∑ c, a c θ = if θ = o then 1 else 0) ∧
      ∀ x c, Complex.ofReal ((T x).mass c) =
        ∑ θ, a c θ * Complex.exp (Complex.I * Complex.ofReal (∑ i, w θ i * x i)) := by
  choose Θ _ a w ha using h
  let z := Classical.choice (T 0).nonempty
  let d (c j : A) : ℂ := if c = j then 1 else 0
  let p (c : A) : Option (Σ j, Θ j) → ℂ :=
    fun θ => θ.elim (d c z) (fun t => (d c t.1 - d c z) * a t.1 t.2)
  let v : Option (Σ j, Θ j) → I → ℝ := fun θ => θ.elim 0 fun t => w t.1 t.2
  refine ⟨_,inferInstance,none,p,v,rfl,?_,?_⟩
  · intro θ
    cases θ with
    | none => simp [p,d]
    | some θ => simp [p,d,← Finset.sum_mul,Finset.sum_sub_distrib]
  intro x c
  have hsum : ∑ j, Complex.ofReal ((T x).mass j) = 1 := by
    rw [← Complex.ofReal_sum,(T x).total,Complex.ofReal_one]
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [p,v,Option.elim_none,Option.elim_some,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,mul_assoc,← Finset.mul_sum,← ha]
  simp [sub_mul,Finset.sum_sub_distrib,hsum,d]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
