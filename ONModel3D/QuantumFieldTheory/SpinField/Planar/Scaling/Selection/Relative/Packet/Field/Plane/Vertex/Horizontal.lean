module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Area
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Sum

/-! Normalized rows are uniformly bounded whenever their common
covariance is summable. The cubic radial state has this property on
the horizontal lattice by its sixth-order estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress Filter
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest Eigen)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem horizontal (s : Radial.System Q Δ) (h : Joint Q) {z : space Q Δ}
    (hz : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 z) (hl : Lowest z) :
    Summable (fun y : Tangent =>
      ⟪insertion s h z (embed (site 0 y)) unit,insertion s h z 0 unit⟫) := by
  obtain ⟨_,_,hs⟩ := plane_sum (p := 6) (by norm_num)
  let D := (2*unit.val+2)^6 * ‖z‖ * ‖insertion s h z 0 unit‖
  refine ((hs 1 le_rfl).1.mul_left (D*2^6)).of_norm_bounded_eventually ?_
  have ht : Tendsto (fun y : Tangent => ‖y‖) cofinite atTop := by
    rw [← cocompact_eq_cofinite]
    exact tendsto_norm_cocompact_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with y hy
  have hr := lateral y
  have hp := zero_lt_one.trans_le (hy.trans hr)
  have he := cost s h hz hl (insertion_inside s h z 0 unit) (embed (site 0 y))
  rw [abs_mul,abs_of_nonneg (by positivity)] at he
  rw [Real.norm_eq_abs]
  refine ((le_div_iff₀' (pow_pos hp 6)).mpr he).trans ?_
  rw [Real.rpow_neg (by positivity),show (6:ℝ) = ↑(6:ℕ) by norm_num,
    Real.rpow_natCast,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hu : 1 + ‖y‖ ≤ 2 * QFTInfra.Foundation.radius (embed (site 0 y)) := by
    linarith only [hy,hr]
  have hd : 0 ≤ D := by unfold D; positivity
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 6) hd
  rwa [mul_pow,← mul_assoc] at hb

theorem all_rows {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : Tangent → ℝ} (hc : Summable c) :
    ∃ B ≥ (0:ℝ), ∀ Y : Tangent → E, (∀ x y, ⟪Y x,Y y⟫ = c (x-y)) →
      ∀ M, ‖row M Y‖ ≤ B := by
  obtain ⟨D,hD⟩ := (average hc).bddAbove_range
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,fun Y hY M => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [← real_inner_self_eq_norm_sq,row,real_inner_smul_left,real_inner_smul_right,
    sum_inner,← mul_assoc,← sq,inv_pow]
  simp only [inner_sum,hY]
  exact hD ⟨M,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
