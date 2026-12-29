module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Place

/-! A pair of dipoles costs only the two same-window singularities
when their signs are reversed. Equal signs remove both edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K Δ s : ℝ}

variable {x y x' y' : Point 2}

def cross (Δ : ℝ) (x x' : Point 2) := 1 + radius (x - x') ^ (-2*Δ)

def signs4 (same : Bool) := ![true,false,same,!same]

theorem twin_neutral (same : Bool) : Thermal.Dose.Neutral.Fourier.charge (signs4 same) = 0 := by
  cases same <;> norm_num [Thermal.Dose.Neutral.Fourier.charge,
    Thermal.Dose.Neutral.Fourier.sign,signs4,Fin.sum_univ_four]

theorem cross_one (Δ : ℝ) (x x' : Point 2) : 1 ≤ cross Δ x x' :=
  le_add_of_nonneg_right (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem edge_le_cross (hd : 0 < Δ) (hx : radius x ≤ 1) (hx' : radius x' ≤ 1) :
    edge Δ x x' ≤ cross Δ x x' := by
  have hm := (mul_le_of_le_one_left (mass_nonneg Δ x') (mass_le hd hx)).trans (mass_le hd hx')
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hm).trans
    (le_add_of_nonneg_left zero_le_one)

theorem twin (hK : 1 ≤ K) (hd : 0 < Δ) (h : Place s ![x,y,x',y'])
    (h₁ : edge Δ x y ≤ K) (h₂ : edge Δ x y' ≤ K)
    (h₃ : edge Δ x' y ≤ K) (h₄ : edge Δ x' y' ≤ K) (same : Bool) :
    ∃ d, Ready Δ (4*K) (h.slice (signs4 same)) d ∧
      (∏ i, d i) = (if same then 1 else cross Δ x x' * cross Δ y y')⁻¹ := by
  let z := ![x,y,x',y']
  have bound (i : Fin 4) : radius (z i) ≤ 1 := (h.upper i).trans (by norm_num)
  have h₁' := (edge_comm Δ y x).le.trans h₁
  have h₂' := (edge_comm Δ y' x).le.trans h₂
  have h₃' := (edge_comm Δ y x').le.trans h₃
  have h₄' := (edge_comm Δ y' x').le.trans h₄
  cases same
  · let B := cross Δ x x'
    let D := cross Δ y y'
    have hB : 1 ≤ B := cross_one ..
    have hD : 1 ≤ D := cross_one ..
    have hx : edge Δ x x' ≤ K*B := (edge_le_cross hd (bound 0) (bound 2)).trans
      (le_mul_of_one_le_left (zero_le_one.trans hB) hK)
    have hy : edge Δ y y' ≤ K*D := (edge_le_cross hd (bound 1) (bound 3)).trans
      (le_mul_of_one_le_left (zero_le_one.trans hD) hK)
    have hx' := (edge_comm Δ x' x).le.trans hx
    have hy' := (edge_comm Δ y' y).le.trans hy
    have hKB := le_mul_of_one_le_right (zero_le_one.trans hK) hB
    have hKD := le_mul_of_one_le_right (zero_le_one.trans hK) hD
    have h₁B := (h₁.trans hKB).trans
      (le_mul_of_one_le_right (zero_le_one.trans (hK.trans hKB)) hD)
    have h₁D := (h₁'.trans hKD).trans
      (le_mul_of_one_le_right (zero_le_one.trans (hK.trans hKD)) hB)
    refine paired hK (h.slice (signs4 false)) (Equiv.refl (Fin 4)) hB hD ?_
    intro i j hij
    change signs4 false i ≠ signs4 false j at hij
    change edge Δ (z i) (z j) ≤ K * fee B D i * fee B D j
    fin_cases i <;> fin_cases j <;> simp [z,signs4,fee] at hij ⊢ <;> assumption
  rw [show (if true then (1:ℝ) else cross Δ x x' * cross Δ y y') = 1*1 by simp]
  refine paired hK (h.slice (signs4 true)) (Equiv.refl (Fin 4)) le_rfl le_rfl ?_
  intro i j hij
  change signs4 true i ≠ signs4 true j at hij
  change edge Δ (z i) (z j) ≤ K * fee 1 1 i * fee 1 1 j
  fin_cases i <;> fin_cases j <;> simp [z,signs4,fee] at hij ⊢ <;> assumption

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
