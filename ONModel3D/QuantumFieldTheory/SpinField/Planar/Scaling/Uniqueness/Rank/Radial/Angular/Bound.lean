module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Price

/-! The two-copy coefficient contains opposite orientations. Only
one factor of the operator norm therefore pays a singular pair. -/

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

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {x y x' y' : Point 2} {M : ℝ}

namespace Profile

variable (r : Profile K Δ)

theorem diagonal_bound (hM : 1 ≤ M) (h : Place s ![x,y]) (hc : edge Δ x y ≤ M) :
    ‖r.diagonal s ![true,false] (by decide) ![x,y]‖ ≤ rate Δ (4*M)^4 := by
  rw [diagonal,r.insert_eq _ _ h]
  let A := r.action (h.slice ![true,false]) (show 2 ≤ 4 by decide)
  have hA := r.single_bound hM h hc A
  refine (Double.both_bound _ _).trans ((mul_le_mul hA hA A.map.opNorm_nonneg
    (A.map.opNorm_nonneg.trans hA)).trans_eq ?_)
  rw [← pow_add]

theorem mixture_bound (hM : 1 ≤ M) (h : Place s ![x,y,x',y'])
    (h₁ : edge Δ x y ≤ M) (h₂ : edge Δ x y' ≤ M)
    (h₃ : edge Δ x' y ≤ M) (h₄ : edge Δ x' y' ≤ M) :
    ‖r.mixture s (signs4 true) (signs4 false) le_rfl ![x,y,x',y']‖ ≤
      rate Δ (4*M)^8 * (cross Δ x x' * cross Δ y y') := by
  rw [mixture,r.insert_eq _ _ h,r.insert_eq _ _ h]
  exact (Double.mixed_bound _ _).trans (r.product_bound hM h h₁ h₂ h₃ h₄ _ _)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
