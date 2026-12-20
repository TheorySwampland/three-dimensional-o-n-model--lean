module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Graph

/-! The complex monomials in center-plane/twoblock.md, lines 9–19.
A letter records the site and whether to conjugate the coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Radial
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
open scoped ComplexConjugate unitInterval

variable {V E Ω : Type}

abbrev Letters (V : Type) := List (V × Bool)

def letter (b : Bool) (z : ℝ × ℝ) : ℂ :=
  if b then conj (z.1 + Complex.I * z.2) else z.1 + Complex.I * z.2

theorem continuous_letter (b : Bool) : Continuous (letter b) := by
  unfold letter
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> fun_prop

def word : Letters V → (V → ℝ × ℝ) → ℂ
  | [], _ => 1
  | (i,b)::p, z => letter b (z i) * word p z

theorem continuous_word (p : Letters V) : Continuous (word p) := by
  induction p with
  | nil => exact continuous_const
  | cons ib p ih => exact ((continuous_letter ib.2).comp (continuous_apply ib.1)).mul ih

def cosine (p : Letters V) (z : V → ℝ × ℝ) : ℝ := (word p z).re

theorem continuous_cosine (p : Letters V) : Continuous (cosine p) :=
  Complex.continuous_re.comp (continuous_word p)

def angular (d : Ω → ℝ × ℝ) (p : Letters V) (z : V → Ω) : ℝ := cosine p (d ∘ z)

theorem continuous_angular [TopologicalSpace Ω] {d : Ω → ℝ × ℝ} (hd : Continuous d)
    (p : Letters V) : Continuous (angular d p) :=
  (continuous_cosine p).comp (continuous_pi fun i => hd.comp (continuous_apply i))

def lengthProduct : Letters V → (V → I) → ℝ
  | [], _ => 1
  | (i,_)::p, u => radius u i * lengthProduct p u

theorem product_mem (p : Letters V) (u : V → I) : lengthProduct p u ∈ Set.Icc (0:ℝ) 1 := by
  induction p with
  | nil => exact ⟨zero_le_one, le_rfl⟩
  | cons ib p ih =>
    have hr : radius u ib.1 ≤ 1 := Real.sqrt_le_one.mpr (u ib.1).property.2
    exact ⟨mul_nonneg (radius_nonneg _ _) ih.1,
      (mul_le_mul hr ih.2 ih.1 zero_le_one).trans_eq (one_mul _)⟩

theorem monotone_product (p : Letters V) : Monotone (lengthProduct p) := by
  induction p with
  | nil => exact monotone_const
  | cons ib p ih =>
    exact fun u v huv => mul_le_mul (radius_mono huv ib.1) (ih huv) (product_mem p u).1
      (radius_nonneg _ _)

theorem word_radius (p : Letters V) (u : V → I) (z : V → ℝ × ℝ) :
    word p (fun i => radius u i • z i) = (lengthProduct p u : ℂ) * word p z := by
  induction p with
  | nil => simp [word, lengthProduct]
  | cons ib p ih =>
    obtain ⟨i,b⟩ := ib
    have h : letter b (radius u i • z i) = (radius u i : ℂ) * letter b (z i) := by
      cases b <;> simp [letter] <;> ring
    rw [word, h, ih, word, lengthProduct, Complex.ofReal_mul]
    ring

theorem cosine_radius (p : Letters V) (u : V → I) (z : V → ℝ × ℝ) :
    cosine p (fun i => radius u i • z i) = lengthProduct p u * cosine p z := by
  rw [cosine, word_radius, Complex.re_ofReal_mul]
  rfl

structure Ordered (P : Sector) : Prop where
  mono : ∀ {V E : Type} [Fintype V] [Fintype E] (x y : E → V)
    {J : E → ℝ} {h : V → ℝ}, 0 ≤ J → 0 ≤ h → ∀ p : Letters V,
      Monotone (average P.μ P.dir x y J h (angular P.dir p))
  mem : ∀ {V E : Type} [Fintype V] [Fintype E] (x y : E → V)
    {J : E → ℝ} {h : V → ℝ}, 0 ≤ J → 0 ≤ h → ∀ (p : Letters V) u,
      average P.μ P.dir x y J h (angular P.dir p) u ∈ Set.Icc (0:ℝ) 1
  assoc : ∀ {V E : Type} [Fintype V] [Fintype E] (x y : E → V)
    {J : E → ℝ} {h : V → ℝ}, 0 ≤ J → 0 ≤ h → ∀ (p : Letters V) (i : V) u,
      average P.μ P.dir x y J h (angular P.dir p) u *
        average P.μ P.dir x y J h (face P.dir i) u ≤
      average P.μ P.dir x y J h (angular P.dir p * face P.dir i) u

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
