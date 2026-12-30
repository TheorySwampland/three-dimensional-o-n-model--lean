module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Angular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Taylor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Feature
import Mathlib.Tactic.Ring

/-! One summable family of Taylor coefficients works throughout the thermal band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Column

open Equator.Loop.Time.Light.Slab
open Matrix NonGaussian
open Planar.Recovery.Plane.Balance.Joint.Column (term term_sqrt_summable term_norm_summable term_sum term_nonneg feature)
open scoped InnerProductSpace

/-- Use the coefficients at the top of the thermal band. Scaling each of
the two coordinates by the square root of the temperature ratio preserves
the bond kernel and keeps every feature bounded by one. -/
theorem taylor :
    ∃ C : ℝ, ∀ (β : Length.Band) (n : ℕ), ∃ (c : ℕ × ℕ → ℝ) (f : ℕ × ℕ → Angular.Bits n → ℝ),
      (∀ k, 0 ≤ c k) ∧ HasSum c C ∧ (∀ k i, |f k i| ≤ 1) ∧
        ∀ i j, HasSum (fun k => (c k)^2 * (f k i * f k j))
          ((Strip.Board.Layer.gram β n * (Strip.Board.Layer.gram β n)ᵀ) i j) := by
  let a (k : ℕ) := Real.sqrt (term betaChi k)
  let c (k : ℕ × ℕ) := a k.1 * a k.2
  have ha (k : ℕ) : 0 ≤ a k := Real.sqrt_nonneg _
  have hc : Summable c :=
    (term_sqrt_summable Threshold.betaChi_pos.le).mul_of_nonneg
      (term_sqrt_summable Threshold.betaChi_pos.le) ha ha
  refine ⟨∑' k, c k, fun β n => ?_⟩
  let v (i : Angular.Bits n) := (Angular.canonical n i).val
  let t := Real.sqrt ((β : ℝ)/betaChi)
  have hχ := Threshold.betaChi_pos
  have hratio := div_nonneg (Length.in_band β.property).1.le hχ.le
  have ht : t ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hχ).2 β.property.2)
  have he : betaChi * t^2 = (β : ℝ) := by
    rw [Real.sq_sqrt hratio,mul_comm,div_mul_cancel₀ _ hχ.ne']
  let u (i : Angular.Bits n) (r : Fin 2) := t * v i r
  let f (k : ℕ × ℕ) (i : Angular.Bits n) : ℝ := (u i 0)^k.1 * (u i 1)^k.2
  refine ⟨c,f,fun k => mul_nonneg (ha _) (ha _),hc.hasSum,?_,?_⟩
  · have hu (i : Angular.Bits n) (r : Fin 2) : |u i r| ≤ 1 := by
      rw [show u i r = t * v i r from rfl, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) ht).trans ?_
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (v i) r).trans_eq
        (mem_sphere_zero_iff_norm.mp (Angular.canonical n i).property)
    intro k i
    change |(u i 0)^k.1 * (u i 1)^k.2| ≤ 1
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (hu i 0))
      (pow_nonneg (abs_nonneg _) _)).trans (by
        rw [one_mul]
        exact pow_le_one₀ (abs_nonneg _) (hu i 1))
  · intro i j
    let X := betaChi * u i 0 * u j 0
    let Y := betaChi * u i 1 * u j 1
    have hsum := (term_sum X).mul (term_sum Y)
      (summable_mul_of_summable_norm (term_norm_summable X) (term_norm_summable Y))
    have htotal : Real.exp X * Real.exp Y = (Strip.Board.Layer.gram β n * (Strip.Board.Layer.gram β n)ᵀ) i j := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Strip.Board.Layer.gram_eq, Kernel.bond, PiLp.inner_apply,
        Real.inner_apply, ← Real.exp_add, X, Y]
      congr 1
      change X+Y = (β : ℝ) * ∑ r : Fin 2, v i r * v j r
      rw [Fin.sum_univ_two,← he]
      dsimp only [X,Y,u]
      ring
    rw [← htotal]
    convert hsum using 1
    funext k
    have ha2 (k : ℕ) : (a k)^2 = term betaChi k :=
      Real.sq_sqrt (term_nonneg Threshold.betaChi_pos.le k)
    simp only [c,mul_pow,ha2]
    simp only [f, X, Y, term, mul_pow]
    ring

open Finset
open scoped Classical

/-- The product of the one-leg expansions preserves the coordinate and
Euclidean bounds and pays one uniform factor for each leg. -/
theorem legs : ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : Length.Band) (n : ℕ) (X : Type) [Fintype X],
    ∃ (L : Type) (_ : Fintype L) (a : L → ℝ) (u v : L → (X → Angular.Bits n) → ℝ),
      (∀ l, 0 ≤ a l) ∧ (∑ l, a l) ≤ C^(Fintype.card X) ∧ (∀ l i, |u l i| ≤ 1) ∧
      (∀ l, ∑ j, (v l j)^2 ≤ 1) ∧
      Matrix.of (Strip.Board.Layer.legs β n (X := X)) = ∑ l, a l • vecMulVec (u l) (v l) := by
  classical
  obtain ⟨C,hC⟩ := taylor
  refine ⟨max 1 (C+1),le_max_left _ _,?_⟩
  intro β n X _
  obtain ⟨c,f,hc,hsum,hf,hgram⟩ := hC β n
  obtain ⟨L,inst,a,u,v,ha,hs,hu,hv,he⟩ := feature (Strip.Board.Layer.gram β n) c f (by
    simpa only [Matrix.smul_apply,smul_eq_mul,vecMulVec_apply] using hgram) hf hc hsum
  let _ : Fintype L := inst
  let a' (l : X → L) : ℝ := ∏ p, a (l p)
  let u' (l : X → L) (i : X → Angular.Bits n) : ℝ := ∏ p, u (l p) (i p)
  let v' (l : X → L) (j : X → Angular.Bits n) : ℝ := ∏ p, v (l p) (j p)
  refine ⟨X → L,inferInstance,a',u',v',?_,?_,?_,?_,?_⟩
  · exact fun l => prod_nonneg fun p _ => ha (l p)
  · change (∑ l : X → L, ∏ p, a (l p)) ≤ _
    rw [← Fintype.prod_sum (fun (_ : X) k => a k),prod_const,card_univ]
    exact pow_le_pow_left₀ (sum_nonneg fun k _ => ha k) (hs.trans (le_max_right _ _)) _
  · intro l i
    change |∏ p, u (l p) (i p)| ≤ 1
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => hu (l p) (i p)
  · intro l
    change (∑ j : X → Angular.Bits n, (∏ p, v (l p) (j p))^2) ≤ 1
    simp only [← Finset.prod_pow,← Fintype.prod_sum (fun p k => (v (l p) k)^2)]
    exact prod_le_one₀ (fun p _ => sum_nonneg fun k _ => sq_nonneg (v (l p) k))
      fun p _ => hv (l p)
  · have hentry (i j : Angular.Bits n) : Strip.Board.Layer.gram β n i j = ∑ k, a k * (u k i * v k j) := by
      simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply] using
        congrArg (fun A : Matrix (Angular.Bits n) (Angular.Bits n) ℝ => A i j) he
    ext i j
    simp only [Strip.Board.Layer.legs,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      vecMulVec_apply,hentry,Fintype.prod_sum,a',u',v',Finset.prod_mul_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Column
end
