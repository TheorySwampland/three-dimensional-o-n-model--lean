module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Factor
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Prefix

/-! The increment-angle integrand after substitution of the polar
radii. At zero shift all factors are real. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

open scoped ComplexConjugate

variable [Fintype E] (u v : E → V) (α : Side E → ℝ) (R : E → ℝ)
  (T : Side E → Fin m → ℝ) (Δ : ℝ)

theorem tableWeight_polar (t : E → ℝ) (x : Vertex V E m → Circle) :
    Large.Plane.tableWeight (χ u v) (strength (fun i => α i * R i.1 * Polar.last (T i))
      (fun a => Polar.rate Δ (T a.1) a.2)) (bias t) x =
      ∏ i : Side E, Complex.exp (Normal.dot (-(shift t i))
        (((R i.1 : ℂ) * x (.inl (dst V i))) * Polar.last (Polar.points (T i) (fun j => x (.inr (i,j)))))
        ((α i : ℂ) * x (.inl (src u v i)))) * (Polar.weight Δ (T i) (fun j => x (.inr (i,j))) : ℂ) := by
  rw [tableWeight_factor]
  refine prod_congr rfl fun i _ => ?_
  rw [Polar.last_points, terminal_dot]
  rfl

theorem tableWeight_zero (x : Vertex V E m → Circle) :
    Large.Plane.tableWeight (χ u v) (strength (fun i => α i * R i.1 * Polar.last (T i))
      (fun a => Polar.rate Δ (T a.1) a.2)) (bias 0) x =
      ((∏ i : Side E, Real.exp
        ((((R i.1 : ℂ) * x (.inl (dst V i))) * Polar.last (Polar.points (T i) (fun j => x (.inr (i,j)))) *
          conj ((α i : ℂ) * x (.inl (src u v i)))).re) * Polar.weight Δ (T i) (fun j => x (.inr (i,j)))) : ℝ) := by
  rw [tableWeight_polar, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  have h : shift (0 : E → ℝ) i = 0 := by simp [shift]
  rw [h, neg_zero, Normal.dot_zero, Complex.ofReal_mul, Complex.ofReal_exp]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
