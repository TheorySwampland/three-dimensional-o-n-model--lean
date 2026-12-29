module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Twin

/-! Charge each of the two possible short edges to a single moving
site. The incoming sheet imposes no further cost in these four slots. -/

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

namespace Initial

variable {a : Sheet} {R : Region a} {Δ M : ℝ}

private theorem pay_four {B D : ℝ} (hM : 1 ≤ M) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (z : Config 2 4) (q : Fin 4 → Bool)
    (hc : ∀ i j, q i ≠ q j → edge Δ (z i) (z j) ≤ M * fee B D i * fee B D j) :
    ∃ d, Small Δ M q z d ∧ (∏ i, d i) = (B*D)⁻¹ := by
  have hf (i) : 0 < fee B D i := zero_lt_one.trans_le (fee_one hB hD i)
  refine ⟨fun i => (fee B D i)⁻¹,⟨fun i => inv_pos.mpr (hf i),
    fun i => inv_le_one_of_one_le₀ (fee_one hB hD i),?_⟩,by simp [fee,Fin.prod_univ_four]⟩
  intro i j
  have h := zero_le_one.trans hM
  apply le_trans _ (show M ≤ 4*M from le_mul_of_one_le_left h (by norm_num))
  rw [slot]
  split
  · exact h
  rw [← mul_inv,inv_mul_le_iff₀ (mul_pos (hf i) (hf j))]
  exact (hc i j ‹_›).trans_eq (by ring)

theorem small_four {u : Location × Location} (hu : u ∈ R.clear) (hd : 0 < Δ)
    (hM : Bounds Δ M R) (b : Bool) :
    ∃ d, Small Δ M (signs4 b) (four u) d ∧
      (∏ i, d i) = (if b then 1 else cross Δ u.1.1 u.2.1 * cross Δ u.1.2 u.2.2)⁻¹ := by
  rcases u with ⟨⟨x,y⟩,⟨x',y'⟩⟩
  have hK := hM.one
  have h₁ := hM.separate x hu.1.1.1 y hu.1.1.2
  have h₂ := hM.separate x hu.1.1.1 y' hu.1.2.2
  have h₃ := hM.separate x' hu.1.2.1 y hu.1.1.2
  have h₄ := hM.separate x' hu.1.2.1 y' hu.1.2.2
  have h := R.quad hu
  change ∃ d, Small Δ M (signs4 b) ![x,y,x',y'] d ∧
    (∏ i, d i) = (if b then 1 else cross Δ x x' * cross Δ y y')⁻¹
  let z := ![x,y,x',y']
  have bound (i : Fin 4) : radius (z i) ≤ 1 := by
    simpa only [Fin.append_left,four,z] using (h.2.2 (Fin.castAdd a.n i)).le
  have h₁' := (edge_comm Δ y x).le.trans h₁
  have h₂' := (edge_comm Δ y' x).le.trans h₂
  have h₃' := (edge_comm Δ y x').le.trans h₃
  have h₄' := (edge_comm Δ y' x').le.trans h₄
  cases b
  · let B := cross Δ x x'
    let D := cross Δ y y'
    have hB : 1 ≤ B := cross_one ..
    have hD : 1 ≤ D := cross_one ..
    have hx : edge Δ x x' ≤ M*B := (edge_le_cross hd (bound 0) (bound 2)).trans
      (le_mul_of_one_le_left (zero_le_one.trans hB) hK)
    have hy : edge Δ y y' ≤ M*D := (edge_le_cross hd (bound 1) (bound 3)).trans
      (le_mul_of_one_le_left (zero_le_one.trans hD) hK)
    have hx' := (edge_comm Δ x' x).le.trans hx
    have hy' := (edge_comm Δ y' y).le.trans hy
    have hKB := le_mul_of_one_le_right (zero_le_one.trans hK) hB
    have hKD := le_mul_of_one_le_right (zero_le_one.trans hK) hD
    have h₁B := (h₁.trans hKB).trans
      (le_mul_of_one_le_right (zero_le_one.trans (hK.trans hKB)) hD)
    have h₁D := (h₁'.trans hKD).trans
      (le_mul_of_one_le_right (zero_le_one.trans (hK.trans hKD)) hB)
    refine pay_four hK hB hD z (signs4 false) ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [z,signs4,fee] at hij ⊢ <;> assumption
  rw [show (if true then (1:ℝ) else cross Δ x x' * cross Δ y y') = 1*1 by simp]
  refine pay_four hK le_rfl le_rfl z (signs4 true) ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [z,signs4,fee] at hij ⊢ <;> assumption

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
