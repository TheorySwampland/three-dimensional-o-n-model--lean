module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power.Peak

/-! A gap above a finite band makes the rescaled orthogonal
remainder vanish. Hence a single positive power gives a
nonzero strong limit along all sufficiently small radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power

open Critical QFTInfra.Foundation QFTInfra.CFT Filter Stress
open Stress.Insertion.Radial
open Stress.Multiple.Expansion
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d p q t : ℝ} {x : Space G Δ}

structure Leading (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (x : Space G Δ) (d : ℝ) (y : Space G Δ) : Prop where
  nonneg : 0 ≤ d
  eigen : Eigen G Δ d y
  positive : 0 < ⟪x,y⟫_ℝ
  limit : Tendsto (fun t : ℝ => (t^d)⁻¹ • flow G Δ t x) (𝓝[>] 0) (𝓝 y)

theorem residual (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hd : 0 ≤ d) (hq : d < q) (hx : x ∈ (Band G Δ q)ᗮ) :
    Tendsto (fun t : ℝ => (t^d)⁻¹ • flow G Δ t x) (𝓝[>] 0) (𝓝 0) := by
  have hp := sub_pos.mpr hq
  have ht := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.mul_const ‖x‖
  rw [Real.zero_rpow hp.ne',zero_mul] at ht
  refine squeeze_zero_norm' ?_ (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with t ht
  have hu : UnitRadius t := ⟨ht.1,ht.2.le⟩
  rw [norm_smul_of_nonneg (inv_pos.mpr (Real.rpow_pos_of_pos ht.1 d)).le,Real.rpow_sub ht.1,
    div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (orthogonal_decay hc hb (hd.trans hq.le) hu hx)
    (inv_pos.mpr (Real.rpow_pos_of_pos ht.1 d)).le

theorem leading (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : ∀ p, FiniteDimensional ℝ (Band G Δ p)) (hx : x ≠ 0) :
    ∃ d y, Leading G Δ x d y := by
  obtain ⟨p,_,b,i,hi⟩ := first hc hb hf hx
  obtain ⟨q,hq,_,he⟩ := band_gap hc hb (lt_add_one p) (hf _)
  have hm := Submodule.orthogonal_le he.le (b.residual x).1
  have hl := (residual hc hb (b.range i).1 ((b.range i).2.trans_lt hq) hm).add hi.limit
  rw [zero_add] at hl
  refine ⟨b.degree i,peak b x (b.degree i),(b.range i).1,peak_eigen b x _,hi.positive,hl.congr' ?_⟩
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with t ht
  have hu : UnitRadius t := ⟨ht.1,ht.2.le⟩
  simp only [map_sub,map_sum,b.component_flow hu,← smul_add,sub_add_cancel]

variable {y : Space G Δ}

theorem Leading.diagonal (h : Leading G Δ x d y) :
    Tendsto (fun t : ℝ => ⟪x,flow G Δ t x⟫_ℝ / t^d) (𝓝[>] 0) (𝓝 ⟪x,y⟫_ℝ) := by
  refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) h.limit).congr fun t => ?_
  rw [real_inner_smul_right,div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power
end
