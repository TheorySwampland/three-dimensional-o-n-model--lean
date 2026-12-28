module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Path
import Mathlib.Analysis.Calculus.MeanValue

/-! Finite Taylor expansion along a special conformal motion. Differentiating
the partial sum leaves just the next special derivative, which vanishes
once its order is greater than the prediction exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Stress.Geometry

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {c : Part} {a : Word} {m : ℕ}

open Gap.Visitor (power power_deriv)

/-- Avoid the ray of poles by taking a nonzero transverse coordinate. -/
def Clear (a : Word) : Prop := ∀ i, a.point i 1 ≠ 0

theorem Clear.off_pole (h : Clear a) (hρ : 0 < ρ) (s : ℝ) (i : Fin a.length) :
    pole (exterior ρ a i) 0 (-s / ρ) ≠ 0 := by
  rw [pole_eq hρ]
  refine smul_ne_zero (inv_pos.mpr hρ).ne' ?_
  intro he
  exact h i (by simpa [axisTime, axis, Pi.single_apply] using congrFun he 1)

/-- Positive factors for Taylor expansion back from s=1 to s=0. -/
def coeff (ρ s : ℝ) (k : ℕ) : ℝ := (ρ⁻¹ * s)^k / (k.factorial : ℝ)

theorem coeff_deriv (ρ s : ℝ) (k : ℕ) :
    HasDerivAt (fun t => coeff ρ t (k+1)) (ρ⁻¹ * coeff ρ s k) s := by
  unfold coeff
  have hd := (((hasDerivAt_id' s).const_mul ρ⁻¹).pow (k + 1)).div_const
    ((k+1).factorial : ℝ)
  convert hd using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.succ_sub_one]
  have hp : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

def along (G : ScalarStressKernel 2 (Fin 2)) (Δ ρ : ℝ) (c : Part) (a : Word)
    (k : ℕ) (s : ℝ) : ℝ :=
  weight Δ ρ s a * power Δ 0 k (Gap.target G c a.label) (motion ρ s a)

def expansion (G : ScalarStressKernel 2 (Fin 2)) (Δ ρ : ℝ) (c : Part) (a : Word)
    (n : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), coeff ρ s k * along G Δ ρ c a k s

def Analytic (G : ScalarStressKernel 2 (Fin 2)) (c : Part) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Function.Injective (Gap.withCenter y) →
    AnalyticAt ℝ (Gap.target G c l) y

theorem motion_distinct (ha : Clear a) (hρ : 0 < ρ) (s : ℝ) :
    Function.Injective (Gap.withCenter (motion ρ s a)) :=
  Gap.Visitor.distinct_twist (distinct_center hρ a) (ha.off_pole hρ s)

theorem along_deriv (h : Analytic G c) (ha : Clear a) (hρ : 0 < ρ)
    (Δ : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (along G Δ ρ c a k) (-ρ⁻¹ * along G Δ ρ c a (k+1) s) s := by
  rw [along, ← mul_assoc]
  exact power_deriv Δ 0 k (h _ (motion_distinct ha hρ s)) (ha.off_pole hρ s)

theorem expansion_deriv (h : Analytic G c) (ha : Clear a) (hρ : 0 < ρ)
    (Δ : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (expansion G Δ ρ c a n)
      (coeff ρ s n * (-ρ⁻¹ * along G Δ ρ c a (n+1) s)) s := by
  induction n with
  | zero =>
    have he : expansion G Δ ρ c a 0 = along G Δ ρ c a 0 := by
      funext t
      simp [expansion, coeff]
    rw [he, show coeff ρ s 0 = 1 by simp [coeff], one_mul]
    exact along_deriv h ha hρ Δ 0 s
  | succ k ih =>
    have he : expansion G Δ ρ c a (k+1) = fun t =>
        expansion G Δ ρ c a k t + coeff ρ t (k+1) * along G Δ ρ c a (k+1) t := by
      funext t
      exact Finset.sum_range_succ _ _
    rw [he]
    convert ih.add ((coeff_deriv ρ s k).mul (along_deriv h ha hρ Δ (k+1) s)) using 1
    ring

theorem expansion_zero (hρ : 0 < ρ) (G : ScalarStressKernel 2 (Fin 2)) (c : Part)
    (a : Word) (Δ : ℝ) (n : ℕ) :
    expansion G Δ ρ c a n 0 = Gap.target G c a.label (exterior ρ a) := by
  rw [expansion, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
  · simp [coeff, along, weight_zero hρ]
  · intro k _ hk
    simp [coeff, zero_pow hk]

def VanishesAbove (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) (c : Part) : Prop :=
  ∀ k : ℕ, p < k → ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m},
    Function.Injective (Gap.withCenter y) → power Δ 0 k (Gap.target G c l) y = 0

theorem exact_expansion (h : Analytic G c) (hz : VanishesAbove G Δ p c)
    (ha : Clear a) (hρ : 0 < ρ) :
    Gap.target G c a.label (exterior ρ a) =
      ∑ k ∈ Finset.range (⌊p⌋₊ + 1), coeff ρ 1 k *
        (weight Δ ρ 1 a * power Δ 0 k (Gap.target G c a.label) (motion ρ 1 a)) := by
  have hd (s : ℝ) : HasDerivAt (expansion G Δ ρ c a ⌊p⌋₊) 0 s := by
    have he := expansion_deriv h ha hρ Δ ⌊p⌋₊ s
    have hp : p < ((⌊p⌋₊ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one p
    rw [along, hz _ hp _ (motion_distinct ha hρ s), mul_zero, mul_zero, mul_zero] at he
    exact he
  rw [← expansion_zero hρ G c a Δ ⌊p⌋₊]
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    0 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
