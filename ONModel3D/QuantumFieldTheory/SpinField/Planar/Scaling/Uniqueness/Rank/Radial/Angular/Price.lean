module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Twin

/-! A single action has a uniform norm. Multiplying both orientations
of a double insertion retains each short edge only once. -/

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

variable {K : Kernel 2} {Δ s M : ℝ}

variable {x y x' y' : Point 2}

namespace Profile

variable (r : Profile K Δ)

include r

theorem single_bound (hM : 1 ≤ M) (h : Place s ![x,y]) (hc : edge Δ x y ≤ M)
    (A : Action K Δ (h.slice ![true,false])) :
    ‖A.map‖ ≤ rate Δ (4*M)^2 := by
  have he (i j : Fin 2) (hij : i ≠ j) :
      edge Δ (![x,y] i) (![x,y] j) ≤ M := by
    have hc' := (edge_comm Δ y x).le.trans hc
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hc | exact hc'
  obtain ⟨d,hd,hp⟩ := single hM (h.slice ![true,false]) le_rfl he
  have hu := r.bound A (by linarith only [hM]) hd
  rw [price,hp,div_one] at hu
  exact hu

theorem twin_bound (hM : 1 ≤ M) (h : Place s ![x,y,x',y'])
    (h₁ : edge Δ x y ≤ M) (h₂ : edge Δ x y' ≤ M)
    (h₃ : edge Δ x' y ≤ M) (h₄ : edge Δ x' y' ≤ M) (same : Bool)
    (A : Action K Δ (h.slice (signs4 same))) :
    ‖A.map‖ ≤ rate Δ (4*M)^4 * (if same then 1 else cross Δ x x' * cross Δ y y') := by
  obtain ⟨d,hd,hp⟩ := twin hM (lt_trans (by norm_num) r.lower) h h₁ h₂ h₃ h₄ same
  have hu := r.bound A (by linarith only [hM]) hd
  rw [price,hp,div_inv_eq_mul] at hu
  exact hu

theorem product_bound (hM : 1 ≤ M) (h : Place s ![x,y,x',y'])
    (h₁ : edge Δ x y ≤ M) (h₂ : edge Δ x y' ≤ M)
    (h₃ : edge Δ x' y ≤ M) (h₄ : edge Δ x' y' ≤ M)
    (A : Action K Δ (h.slice (signs4 true))) (B : Action K Δ (h.slice (signs4 false))) :
    ‖A.map‖ * ‖B.map‖ ≤ rate Δ (4*M)^8 * (cross Δ x x' * cross Δ y y') := by
  have hp := r.twin_bound hM h h₁ h₂ h₃ h₄ true A
  have hn := r.twin_bound hM h h₁ h₂ h₃ h₄ false B
  rw [ite_eq_left rfl,mul_one] at hp
  rw [ite_eq_right Bool.false_ne_true] at hn
  refine (mul_le_mul hp hn B.map.opNorm_nonneg (A.map.opNorm_nonneg.trans hp)).trans_eq ?_
  rw [← mul_assoc,← pow_add]

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
