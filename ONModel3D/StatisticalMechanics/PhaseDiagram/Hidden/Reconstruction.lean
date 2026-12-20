module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Regular
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.OuterTilt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.AngleGap
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-! Recovery at fixed projection, continuity/resample.md, line 138,
and continuity/state.md, line 23. After removing the two radii from
the plane bond, square recovery gives a single global multiplier,
possibly after conjugation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open scoped ComplexConjugate
open QuantumFieldTheory.SpinField.Critical
open Activation (pr)
open Charge (coord discRadius)
open Length (exteriorAngle)

variable {N : ℕ+} {i j : Fin N} {σ τ : SpinConfiguration N}

theorem coord_exteriorAngle (hij : i ≠ j) (σ : SpinConfiguration N) (x : Site) :
    coord i j (σ x) = (discRadius (pr i j σ x) : ℂ) * (XY.point (exteriorAngle i j σ x) : ℂ) := by
  rw [join_of_exteriorAngle hij σ rfl x, Charge.coord_joinSpin]

theorem planeBond_exteriorAngle (hij : i ≠ j) (e : LatticeBond) (σ : SpinConfiguration N) :
    planeBond i j e σ = radiusPair (pr i j σ) e * bondValue 2 e (exteriorAngle i j σ) := by
  have h := bondValue_split hij e σ
  rw [bondValue_apply, join_of_exteriorAngle hij σ rfl e.1,
    join_of_exteriorAngle hij σ rfl (target e), Charge.inner_joinSpin] at h
  rw [bondValue_apply, XY.inner_eq, XY.re, div_eq_mul_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj]
  exact (add_left_cancel h).symm

theorem bondField_exteriorAngle (hij : i ≠ j)
    (hr : ∀ x, 0 < discRadius (pr i j σ x))
    (hp : pr i j σ = pr i j τ) (he : bondField N σ = bondField N τ) :
    bondField 2 (exteriorAngle i j σ) = bondField 2 (exteriorAngle i j τ) := by
  funext e
  apply Subtype.ext
  have h := planeBond_eq_of_bondField hij hp he e
  rw [planeBond_exteriorAngle hij, planeBond_exteriorAngle hij, ← hp] at h
  have hpos : 0 < radiusPair (pr i j σ) e := mul_pos (hr e.1) (hr (target e))
  exact mul_left_cancel₀ hpos.ne' h

theorem recover_angle (hij : i ≠ j)
    (hs : XY.SquareRegular (exteriorAngle i j σ))
    (hr : ∀ x, 0 < discRadius (pr i j σ x))
    (hp : pr i j σ = pr i j τ) (he : bondField N σ = bondField N τ) :
    ∃ a : Circle, (∀ x, coord i j (τ x) = (a : ℂ) * coord i j (σ x)) ∨
      (∀ x, coord i j (τ x) = (a : ℂ) * conj (coord i j (σ x))) := by
  rcases hs.dichotomy (bondField_exteriorAngle hij hr hp he).symm with h | h
  · obtain ⟨a,ha⟩ := XY.common_multiplier
      (u := fun x => XY.point (exteriorAngle i j τ x))
      (v := fun x => XY.point (exteriorAngle i j σ x)) h
    refine ⟨a, .inl fun x => ?_⟩
    rw [coord_exteriorAngle hij τ, coord_exteriorAngle hij σ, hp, ha x, Circle.coe_mul,
      mul_left_comm]
  · obtain ⟨a,ha⟩ := XY.common_multiplier
      (u := fun x => XY.point (exteriorAngle i j τ x))
      (v := fun x => (XY.point (exteriorAngle i j σ x))⁻¹)
      (fun x k => (h x k).trans (inv_div' _ _))
    refine ⟨a, .inr fun x => ?_⟩
    rw [coord_exteriorAngle hij τ, coord_exteriorAngle hij σ, hp, ha x, Circle.coe_mul,
      Circle.coe_inv_eq_conj, map_mul, Complex.conj_ofReal, mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
