module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance

/-! Two narrow pairs separated by at least the reference radius
have all four cross distances in one annulus. Apply the annular bound
there and decrease its radius to the reference radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Critical Scaling Scaling.Collision QFTInfra.Foundation
open Quad (d d_symm d_triangle d_self d_nonneg)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α r : ℝ}
  {P Q : Pair} {x y u v : Point 2}

theorem Clear.swap (h : Clear r P Q) : Clear r Q P := by
  have flip {a b : Point 2} (hb : r ≤ d a b) : r ≤ d b a := hb.trans_eq (d_symm a b)
  exact ⟨flip h.1, flip h.2.2.1, flip h.2.1, flip h.2.2.2⟩

theorem Clear.cross (h : Clear r P Q) (hr : 0 < r) : Quad.Cross P.1 P.2 Q.1 Q.2 := by
  have ne {a b : Point 2} (hb : r ≤ d a b) : a ≠ b := by
    rintro rfl
    exact hr.not_ge (hb.trans_eq (d_self a))
  exact ⟨ne h.1, ne h.2.1, ne h.2.2.1, ne h.2.2.2⟩

private theorem near_range (hr : 0 < r) (ha : r ≤ d x y) (hb : r ≤ d u v)
    (hp : d x u ≤ r/2) (hq : d y v ≤ r/2) : Quad.Range (d x y) u v := by
  constructor
  · linarith only [hb, hp, hq, d_triangle x y u, d_triangle u y v, d_symm v y]
  · linarith only [hr, ha, hp, hq, d_triangle u v x, d_triangle x v y, d_symm u x]

private theorem small_span (hr : 0 < r) (hc : Clear r P Q)
    (hp : width P ≤ r/2) (hq : width Q ≤ r/2) :
    Quad.Span (d P.1 Q.1) P.1 P.2 Q.1 Q.2 := by
  have self (a : Point 2) : d a a ≤ r/2 := (d_self a).trans_le (half_pos hr).le
  exact ⟨near_range hr hc.1 hc.1 (self _) (self _),
    near_range hr hc.1 hc.2.1 (self _) hq,
    near_range hr hc.1 hc.2.2.1 hp (self _),
    near_range hr hc.1 hc.2.2.2 hp hq⟩

theorem small (h : Quad.Data ν S z μ Δ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ {P Q : Pair}, Clear r P Q →
      width P ≤ r/2 → width Q ≤ r/2 →
      Quad.F ν z P.1 P.2 Q.1 Q.2 ≤
        C * (green Δ r)^2 * (width P/r)^α * (width Q/r)^α := by
  obtain ⟨C,hC,hb⟩ := Quad.upper h
  refine ⟨C,hC,?_⟩
  intro r hr P Q hc hp hq
  have hd := Real.rpow_le_rpow_of_nonpos hr hc.1
    (show -2*(2*Δ+α) ≤ 0 by linarith only [h.lower,h.pos])
  have hx := d_nonneg P.1 P.2
  have hy := d_nonneg Q.1 Q.2
  refine (hb (hr.trans_le hc.1) (small_span hr hc hp hq)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd hC.le) (Real.rpow_nonneg hx α))
    (Real.rpow_nonneg hy α)).trans_eq ?_
  rw [width, width, green, Real.div_rpow hx hr.le, Real.div_rpow hy hr.le,
    show -2*(2*Δ+α) = -2*Δ + -2*Δ - α - α by ring,
    Real.rpow_sub hr, Real.rpow_sub hr, Real.rpow_add hr]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
