module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expand the product of the sums over the layers. A term in the
expansion uses just one cell per layer, so there is no disjointness
condition on different cells in the same layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset MeasureTheory StatisticalMechanics
open Plane (sample)
open Prior.Volume (Config integrable)

variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {m n : ℕ} {A B C : ℝ}

/-- A continuous test in a translated cube contained in the ambient volume. -/
structure Cell (m : ℕ) (B : ℝ) where
  centre : Site
  radius : ℕ
  value : Config → ℝ
  test : Local radius value B
  support : move centre (box (4*radius)) ⊆ box m

namespace Cell

def region (s : Cell m B) := move s.centre (box (4*s.radius))

def read (s : Cell m B) (x : Config) : ℝ := s.value (shift s.centre x)

theorem continuous (s : Cell m B) : Continuous s.read :=
  s.test.continuous.comp (continuous_shift _)

theorem nonneg (s : Cell m B) (x : Config) : 0 ≤ s.read x :=
  s.test.nonneg _

def amount (T : ∀ i, J i → Cell m B) (i : I) (x : Config) :=
  ∑ j, (T i j).read x

omit [Fintype I] in
theorem continuous_amount (T : ∀ i, J i → Cell m B) (i : I) : Continuous (amount T i) :=
  continuous_finsetSum _ fun j _ => (T i j).continuous

omit [Fintype I] in
theorem amount_nonneg (T : ∀ i, J i → Cell m B) (i : I) (x : Config) :
    0 ≤ amount T i x := sum_nonneg fun j _ => (T i j).nonneg _

def Separated (T : ∀ i, J i → Cell m B) : Prop :=
  ∀ i k, i ≠ k → ∀ j l, Disjoint (T i j).region (T k l).region

theorem selections (hc : Price C)
    (T : ∀ i, J i → Cell m B) (hd : Separated T) :
    (∫ x, ∏ i, amount T i x ∂(sample m).toMeasure) ≤
      ∏ i, (Fintype.card (J i) : ℝ) * (C*B) := by
  classical
  let F := fun (u : ∀ i, J i) (x : Config) => ∏ i, (T i (u i)).read x
  have he (x : Config) : ∏ i, amount T i x = ∑ u, F u x :=
    Fintype.prod_sum (κ := J) (fun i j => (T i j).read x)
  have hi (u : ∀ i, J i) (_ : u ∈ univ) : Integrable (F u) (sample m).toMeasure :=
    integrable (continuous_finsetProd _ fun i _ => (T i (u i)).continuous) _
  have hs (u : ∀ i, J i) : (∫ x, F u x ∂(sample m).toMeasure) ≤ (C*B)^Fintype.card I :=
    hc.product (fun i => (T i (u i)).test) (fun i => (T i (u i)).support)
      (fun i k hik => hd i k hik _ _)
  simp_rw [he]
  rw [integral_finsetSum _ hi,prod_mul_distrib,prod_const,card_univ]
  refine (sum_le_sum fun u _ => hs u).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_pi,Nat.cast_prod]

theorem total (hc : Price C) (hb : 0 ≤ B) (T : ∀ i, J i → Cell m B)
    (hd : Separated T) (hi : Fintype.card I = n^2)
    (hj : ∀ i, (Fintype.card (J i) : ℝ) ≤ A*(n:ℝ)^3) :
    (∫ x, ∏ i, amount T i x ∂(sample m).toMeasure) ≤
      (A*(C*B)*(n:ℝ)^3)^(n^2) := by
  refine (selections hc T hd).trans ?_
  rw [← hi,← card_univ,← prod_const]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc.pos.le hb))
    fun i _ => ?_
  rw [mul_right_comm A]
  exact mul_le_mul_of_nonneg_right (hj i) (mul_nonneg hc.pos.le hb)

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
