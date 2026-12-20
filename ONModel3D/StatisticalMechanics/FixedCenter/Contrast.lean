module

public import ONModel3D.StatisticalMechanics.FixedCenter.Word
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Order

/-! The two increasing tests (1) in center-plane/twoblock.md. For either
choice of sign their first argument is increasing and the second is decreasing
on the unit square. -/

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

variable {V E : Type} {P Q : Sector} {t : ℝ}

def contrast (t x y : ℝ) := x - y + t * (x*y)

theorem contrast_swap (t x y : ℝ) : contrast (-t) y x = -contrast t x y := by
  unfold contrast
  ring

theorem contrast_coeff (ht : t ∈ Set.Icc (-1:ℝ) 1) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ 1 + t*y := by
  linarith only [hy.2, mul_le_mul_of_nonneg_right ht.1 hy.1]

theorem contrast_mono (ht : t ∈ Set.Icc (-1:ℝ) 1) {x x' y y' : ℝ}
    (hx : x' ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : x ≤ x') (k : y' ≤ y) : contrast t x y ≤ contrast t x' y' := by
  have hn : -t ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  unfold contrast
  linarith only [mul_nonneg (contrast_coeff ht hy) (sub_nonneg.mpr h),
    mul_nonneg (contrast_coeff hn hx) (sub_nonneg.mpr k)]

def score (t : ℝ) (p q : Letters V) (s : V → Coords) :=
  contrast t (cosine p fun i => (s i).1) (cosine q fun i => (s i).2)

theorem continuous_score (t : ℝ) (p q : Letters V) : Continuous (score t p q) := by
  have hp : Continuous fun s : V → Coords => cosine p fun i => (s i).1 :=
    (continuous_cosine p).comp (continuous_pi fun i => continuous_fst.comp (continuous_apply i))
  have hq : Continuous fun s : V → Coords => cosine q fun i => (s i).2 :=
    (continuous_cosine q).comp (continuous_pi fun i => continuous_snd.comp (continuous_apply i))
  exact (hp.sub hq).add ((hp.mul hq).const_mul t)

theorem score_sample (P Q : Sector) (t : ℝ) (p q : Letters V)
    (u : V → I) (a : V → P.Ω) (b : V → Q.Ω) :
    score t p q (sample P Q u a b) =
      contrast t (lengthProduct p u * angular P.dir p a)
        (lengthProduct q (otherBlock u) * angular Q.dir q b) := by
  unfold angular
  rw [← cosine_radius, ← cosine_radius]
  rfl

variable [Fintype V] [Fintype E]

def response (P : Sector) (x y : E → V) (J : E → ℝ) (h : V → ℝ) (p : Letters V)
    (u : V → I) : ℝ :=
  lengthProduct p u * average P.μ P.dir x y J h (angular P.dir p) u

theorem Ordered.response_mem (hp : Ordered P) (x y : E → V)
    {J : E → ℝ} {h : V → ℝ} (hJ : 0 ≤ J) (hh : 0 ≤ h) (p : Letters V) (u : V → I) :
    response P x y J h p u ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := product_mem p u
  obtain ⟨ha,hb⟩ := hp.mem x y hJ hh p u
  exact ⟨mul_nonneg hl ha,(mul_le_mul hu hb ha zero_le_one).trans_eq (one_mul _)⟩

theorem Ordered.monotone_response (hp : Ordered P) (x y : E → V)
    {J : E → ℝ} {h : V → ℝ} (hJ : 0 ≤ J) (hh : 0 ≤ h) (p : Letters V) :
    Monotone (response P x y J h p) :=
  fun u v huv => mul_le_mul (monotone_product p huv) (hp.mono x y hJ hh p huv)
    (hp.mem x y hJ hh p u).1 (product_mem p v).1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
