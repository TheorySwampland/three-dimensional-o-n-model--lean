module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Singular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction.Yukawa

/-! A positive axial reading makes every separated radius visible
and forces a diverging pair at short distances. The joint spectrum,
not a power bound on the lattice, supplies both facts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation (Point)
open Thermal.Crossing.Contraction (mixture)
open Fuse (Singular radius_limit)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1)

include hν hS hp hQ

theorem radial_order {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y * line Q y ≤ x * line Q x := by
  obtain ⟨m, hm⟩ := mixture hν hS hp hQ
  have hy := hx.trans_le hxy
  let F (u t : ℝ) := Real.exp (-(u*t))
  have he (u : ℝ) (ha : 0 < u) : u * line Q u = ∫ t, F u t ∂m := by
    have h : line Q u = (∫ t, F u t ∂m) / u := hm.axis u ha
    rw [h, mul_div_cancel₀ _ ha.ne']
  rw [he y hy, he x hx]
  refine integral_mono_ae (hm.integrable _ hy) (hm.integrable _ hx) ?_
  filter_upwards [hm.nonneg] with t ht
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hxy ht))

include hu

theorem positive (r : ℝ) (hr : 0 < r) : 0 < line Q r := by
  obtain ⟨m, hm⟩ := mixture hν hS hp hQ
  let F (u t : ℝ) := Real.exp (-(u*t))
  have he (u : ℝ) (ha : 0 < u) : line Q u = (∫ t, F u t ∂m) / u := hm.axis u ha
  have hn : m ≠ 0 := by
    intro hz
    rw [he 1 one_pos, hz, integral_zero_measure, zero_div] at hu
    exact lt_irrefl _ hu
  have : NeZero m := ⟨hn⟩
  rw [he r hr]
  refine div_pos ((integral_pos_iff_support_of_nonneg
    (fun t => (Real.exp_pos _).le) (hm.integrable _ hr)).mpr ?_) hr
  have he' : Function.support (F r) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [he']
  exact Measure.measure_univ_pos.mpr hn

theorem singular : Singular (Magnetic.kernel Q) := by
  intro a
  have hr := radius_limit a
  have hm := (tendsto_inv_nhdsGT_zero.comp hr).const_mul_atTop hu
  refine tendsto_atTop_mono' _ ?_ (hm.const_mul_atTop two_pos)
  filter_upwards [self_mem_nhdsWithin, hr.eventually (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)))] with b hb hlt
  have hn : a ≠ b := Ne.symm hb
  have hd := radius_pos (sub_ne_zero.mpr hn)
  have hle := radial_order hν hS hp hQ hd (le_of_lt hlt)
  rw [one_mul] at hle
  rw [Fuse.pair, radial hν hS hp hQ hn]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [Function.comp_apply, ← div_eq_mul_inv, div_le_iff₀ hd, mul_comm _ (radius (a-b))]
  exact hle

theorem normalized_singular : Singular (normalizedKernel Q) := by
  intro a
  have ht := singular hν hS hp hQ hu a
  refine (ht.const_mul_atTop (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu)) 2)).congr ?_
  intro b
  rw [Fuse.pair, Fuse.pair, normalizedKernel, mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible
