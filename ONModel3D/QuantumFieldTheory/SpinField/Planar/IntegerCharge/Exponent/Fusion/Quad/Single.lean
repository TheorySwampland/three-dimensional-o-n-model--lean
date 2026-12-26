module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Triangle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Upper
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! One narrow pair, with no restriction on the ratio of the other
two distances. Each step doubles the distance to the common anchor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Critical Critical.Interaction Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

variable {x y u v : Point 2} {r C : ℝ}

theorem away (hr : 0 < r) (h : r ≤ d x u) : x ≠ u := by
  rintro rfl
  exact (hr.trans_le h).ne (d_self _).symm

theorem beyond (hr : 0 < r) (hs : d x y ≤ r/2) (hu : r ≤ d x u) : y ≠ u := by
  rintro rfl
  linarith

private theorem block_span (hr : 0 < r) (hs : d x y ≤ r/2)
    (hu : r ≤ d x u) (hu' : d x u ≤ 2*r) : Range r x u ∧ Range r y u := by
  refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
  · linarith only [hs,hu,d_triangle x u y]
  · linarith only [hs,hu',hr,d_triangle y u x,d_symm y x]

theorem annular (h : Data ν S z μ Δ α) :
    ∃ C : ℝ, 0 < C ∧ Annular ν z Δ α C := by
  obtain ⟨B,hB,hb⟩ := upper h
  refine ⟨B * (4:ℝ)^α / ((2:ℝ)^(-2*Δ))^2, by positivity, ?_⟩
  intro r hr x y u v hs hu hu' hv hv'
  obtain ⟨a,b⟩ := block_span hr hs hu hu'
  obtain ⟨c,d'⟩ := block_span hr hs hv hv'
  have hc : Span r x y u v := ⟨a,c,b,d'⟩
  have hk (w : Point 2) (hw : r ≤ d x w) (hw' : d x w ≤ 2*r) :
      (2*r)^(-2*Δ) ≤ powerKernel Δ x w :=
    Real.rpow_le_rpow_of_nonpos (hr.trans_le hw) hw' (by linarith only [h.lower])
  exact pay_annulus hr hB (d_nonneg ..) (d_nonneg ..)
    (by linarith only [d_triangle u v x, d_symm u x,hu',hv'])
    h.pos (hk u hu hu') (hk v hv hv') (hb hr hc)

theorem twice (x u : Point 2) : d x (x + (2:ℝ) • (u-x)) = 2 * d x u := by
  rw [d, show x - (x + (2:ℝ) • (u-x)) = (2:ℝ) • (x-u) by
    rw [← neg_sub x u, smul_neg]; abel, Basic.radius_scale _ zero_lt_two]
  rfl

private theorem along (h : Data ν S z μ Δ α) (hC : 0 < C) (ha : Annular ν z Δ α C)
    (m : ℕ) (hr : 0 < d x u) (hs : d x y ≤ d x u/2) (hv : d x u ≤ d x v)
    (hv' : d x v ≤ (2:ℝ)^m * d x u) :
    D ν z Δ x y u v ≤ C/(1-(1/2:ℝ)^α) * (d x y/d x u)^α := by
  have hp : 0 < 1-(1/2:ℝ)^α :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) h.pos)
  have hc : C ≤ C/(1-(1/2:ℝ)^α) := by
    rw [le_div_iff₀ hp]
    exact mul_le_of_le_one_right hC.le (sub_le_self _ (by positivity))
  induction m generalizing u with
  | zero =>
    rw [pow_zero,one_mul] at hv'
    refine (ha hr hs le_rfl (by linarith) hv (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (div_nonneg (d_nonneg ..) hr.le) _)
  | succ n ih =>
    by_cases hn : d x v ≤ 2 * d x u
    · refine (ha hr hs le_rfl (by linarith) hv hn).trans ?_
      exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (div_nonneg (d_nonneg ..) hr.le) _)
    let w := x + (2:ℝ) • (u-x)
    have he : d x w = 2 * d x u := twice x u
    have hwu : d x u ≤ d x w := by linarith
    have hsep : Cross x y u v :=
      ⟨away hr le_rfl, away hr hv, beyond hr hs le_rfl, beyond hr hs hv⟩
    have hl := ha hr hs (u := u) le_rfl (by linarith) hwu he.le
    have hq : d x v ≤ (2:ℝ)^n * d x w := by
      rw [he,← mul_assoc,← pow_succ]
      exact hv'
    have hh := ih (hr.trans_le hwu) (hs.trans (by linarith)) (by linarith) hq
    refine (dist_triangle h hsep (away hr hwu) (beyond hr hs hwu)).trans ?_
    refine (add_le_add hl hh).trans_eq ?_
    rw [he,absorb h.pos hr (d_nonneg ..)]

theorem single (h : Data ν S z μ Δ α) : ∃ C : ℝ, 0 < C ∧ Single ν z Δ α C := by
  obtain ⟨C,hC,ha⟩ := annular h
  have hp : 0 < 1-(1/2:ℝ)^α :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) h.pos)
  have hc := div_pos hC hp
  refine ⟨_, hc, ?_⟩
  intro r hr x y u v hs hu hv
  rw [← div_le_iff₀ (mul_pos (powerKernel_pos Δ (away hr hu)) (powerKernel_pos Δ (away hr hv)))]
  have aux {a b : Point 2} (hu : r ≤ d x a) (hv : d x a ≤ d x b) :
      D ν z Δ x y a b ≤ C/(1-(1/2:ℝ)^α) * (d x y/r)^α := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (d x b / d x a) one_lt_two
    have hm' := (div_lt_iff₀ (hr.trans_le hu)).mp hm
    refine (along h hC ha m (hr.trans_le hu) (hs.trans (by linarith)) hv hm'.le).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg (d_nonneg ..) (hr.le.trans hu))
      (div_le_div_of_nonneg_left (d_nonneg ..) hr hu) h.pos.le) hc.le
  rcases le_total (d x u) (d x v) with he|he
  · exact aux hu he
  · rw [comm_right ν z x y u v, mul_comm (powerKernel Δ x u)]
    exact aux hv he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
end
