module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Markov

/-! Choose one self-adjoint insertion for each real component and spacing, valid simultaneously on every ordered word. Spectral truncation preserves self-adjointness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical.Rotation (Positive Spaced Start prepend mirrorPair chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (insertionPointCenters)
open Half (Side Space gram axis)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}
    {i : Fin 3} {x : Config 2 k} {y : Config 2 l} {t : ℝ}

open NonzeroQFT
open Real (exp log)
variable [f.NeBot] {h : Limit.Joint ν η f v}

structure Family (h : Limit.Joint ν η f v) (i : Fin 3) where
  A : Tag → (t : ℝ) → 0 < t → Space h i →ₗ.[ℂ] Space h i
  self : ∀ j t ht, IsSelfAdjoint (A j t ht)
  acts : ∀ j t ht (w : Start 4 i) (n : ℕ),
    (chain h j t w n,chain h j t w (n+1)) ∈ (A j t ht).graph

theorem exists_family (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8) (i : Fin 3) :
    Nonempty (Family h i) := by
  have he (j : Tag) (t : ℝ) (ht : 0 < t) :
      ∃ A : Space h i →ₗ.[ℂ] Space h i, IsSelfAdjoint A ∧ ∀ (w : Start 4 i) (n : ℕ),
        (chain h j t w n,chain h j t w (n+1)) ∈ A.graph := by
    obtain ⟨A,ha,hb,_⟩ := operator (chain h (i := i) j t)
      (chain_symmetric h j ht) (analytic h hη hη' ht j)
    exact ⟨A,ha,hb⟩
  choose A ha hb using he
  exact ⟨⟨A,ha,hb⟩⟩

namespace Family

variable (D : Family h i)

def cut (j : Tag) (t R : ℝ) : Space h i →L[ℂ] Space h i :=
  if ht : 0 < t then insertionSpectralCutoff (D.self j t ht) R else 0

theorem cut_eq (j : Tag) (ht : 0 < t) (R : ℝ) :
    D.cut j t R = insertionSpectralCutoff (D.self j t ht) R :=
  dite_eq_left ht

theorem norm_cut {R : ℝ} (j : Tag) (ht : 0 < t) (hR : 0 ≤ R) : ‖D.cut j t R‖ ≤ R := by
  rw [D.cut_eq j ht]
  exact norm_insertionSpectralCutoff_le _ hR

theorem self_cut {R : ℝ} (j : Tag) (ht : 0 < t) (hR : 0 ≤ R) :
    IsSelfAdjoint (D.cut j t R) := by
  rw [D.cut_eq j ht]
  exact insertionSpectralCutoff_isSelfAdjoint _ hR

theorem error_along {C q r : ℝ} (hc : Scale.Along ν η C f v) (hC : 0 < C)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1) (hrt : r ≤ t)
    (a : Fin k → Tag) (j : Tag) (hx : Spaced i r x) (hq : 16384 * log (exp 1 + k) ≤ q) :
    ‖D.cut j t (price C η r * q^2) (vector h i a x) -
      vector h i (Fin.cons j a) (prepend i t x)‖ ≤
      price C η r ^ (k+1) * exp (-(log 2/2) * exp (q/16)) := by
  let w : Start 4 i := ⟨k,a,x,hx.positive hr⟩
  have he := tail (D.self j t ht) (chain h j t w)
    (D.acts j t ht w) k (zero_lt_one.trans_le (price_one hC hη' hr hr')) hq
    (growth_along h hc hC hη hη' ht hr hr' hrt j w hx)
  rw [chain_zero,chain_one] at he
  rw [D.cut_eq j ht]
  exact he

theorem error {C q r : ℝ} (hc : Scale.Control ν η C) (hC : 0 < C)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1) (hrt : r ≤ t)
    (a : Fin k → Tag) (j : Tag) (hx : Spaced i r x) (hq : 16384 * log (exp 1 + k) ≤ q) :
    ‖D.cut j t (price C η r * q^2) (vector h i a x) -
      vector h i (Fin.cons j a) (prepend i t x)‖ ≤
      price C η r ^ (k+1) * exp (-(log 2/2) * exp (q/16)) :=
  error_along D (hc.along h.selected) hC hη hη' ht hr hr' hrt a j hx hq

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion
end
