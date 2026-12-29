module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power.Peak

/-! The last visible eigenvalue of a finite backward orbit. Only the
individual band containing the orbit must be finite. Its dimension and
the spacings of its eigenvalues need no control at other endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge

open Critical QFTInfra.Foundation QFTInfra.CFT Filter Stress
open Stress.Insertion.Radial
open Stress.Multiple.Expansion
open Dose.Sphere.Power (peak peak_eigen)
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ J t : ℝ} {x y : Space G Δ}
    {b : Modes G Δ J} {i : Index G Δ J}

def Last (b : Modes G Δ J) (x : Space G Δ) (i : Index G Δ J) : Prop :=
  ⟪(b.basis i).val,x⟫_ℝ ≠ 0 ∧
  ∀ j, ⟪(b.basis j).val,x⟫_ℝ ≠ 0 → b.degree j ≤ b.degree i

theorem expand (b : Modes G Δ J) (hx : x ∈ Band G Δ J) :
    x = ∑ j, b.component x j := by
  have hs : (∑ j, b.component x j) ∈ Band G Δ J := Submodule.sum_mem _
    fun j _ => Submodule.smul_mem _ _ (b.basis j).property
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((b.residual x).1 _ ((Band G Δ J).sub_mem hx hs)))

theorem last (b : Modes G Δ J) (hx : x ∈ Band G Δ J) (hn : x ≠ 0) :
    ∃ i, Last b x i := by
  classical
  let I := Finset.univ.filter fun i => ⟪(b.basis i).val,x⟫_ℝ ≠ 0
  have hs : I.Nonempty := by
    by_contra h
    apply hn
    rw [expand b hx]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hz : ⟪(b.basis j).val,x⟫_ℝ = 0 := by
      by_contra he
      exact h ⟨_,Finset.mem_filter.mpr ⟨hj,he⟩⟩
    rw [Modes.component,hz,zero_smul]
  obtain ⟨i,hi,hl⟩ := Finset.exists_max_image I b.degree hs
  exact ⟨i,(Finset.mem_filter.mp hi).2,fun j hj =>
    hl _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)⟩

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

include hc hb in
theorem recover (b : Modes G Δ J) (ht : UnitRadius t)
    (hy : flow G Δ t y = x) (j : Index G Δ J) :
    b.component y j = (t ^ b.degree j)⁻¹ • b.component x j := by
  rw [Modes.component,Modes.component,← hy,← flow_symm hc hb ht,b.law j t ht,
    real_inner_smul_left,smul_smul,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ht.1 _).ne']

variable (hl : Last b x i)
include hl

include hc hb in
theorem Last.band (hy : y ∈ Band G Δ J) (ht : UnitRadius t)
    (he : flow G Δ t y = x) : y ∈ Band G Δ (b.degree i) := by
  rw [expand b hy]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [recover hc hb b ht he]
  by_cases hz : ⟪(b.basis j).val,x⟫_ℝ = 0
  · rw [Modes.component,hz,zero_smul,smul_zero]
    exact Submodule.zero_mem _
  have hh : Eigen G Δ (b.degree j) (b.component x j) := fun _ hu => b.component_flow hu x j
  exact Submodule.smul_mem _ _ (band_mono (hl.2 j hz) hh.band)

include hc hb in
theorem Last.limit {r : ℕ → ℝ} {u : ℕ → Space G Δ}
    (hr : ∀ k, UnitRadius (r k)) (ht : Tendsto r atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Band G Δ J) (he : ∀ k, flow G Δ (r k) (u k) = x) :
    Tendsto (fun k => (r k)^b.degree i • u k) atTop (𝓝 (peak b x (b.degree i))) := by
  have h (k) : u k = ∑ j, ((r k) ^ b.degree j)⁻¹ • b.component x j :=
    (expand b (hu k)).trans (Finset.sum_congr rfl fun j _ => recover hc hb b (hr k) (he k) j)
  simp only [h,Finset.smul_sum,peak]
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases hd : b.degree j = b.degree i
  · rw [ite_eq_left hd]
    refine tendsto_const_nhds.congr fun k => ?_
    rw [hd,smul_inv_smul₀ (Real.rpow_pos_of_pos (hr k).1 _).ne']
  rw [ite_eq_right hd]
  by_cases hz : ⟪(b.basis j).val,x⟫_ℝ = 0
  · simp only [Modes.component,hz,zero_smul,smul_zero]
    exact tendsto_const_nhds
  have hp := sub_pos.mpr ((hl.2 j hz).lt_of_ne hd)
  have hs := ((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.comp ht).smul_const
    (b.component x j)
  rw [Real.zero_rpow hp.ne',zero_smul] at hs
  refine hs.congr fun k => ?_
  rw [Function.comp_apply,Real.rpow_sub (hr k).1,smul_smul,div_eq_mul_inv]

include hc hb in
theorem Last.nonzero {r : ℕ → ℝ} {u : ℕ → Space G Δ}
    (hr : ∀ k, UnitRadius (r k)) (ht : Tendsto r atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Band G Δ J) (he : ∀ k, flow G Δ (r k) (u k) = x) :
    peak b x (b.degree i) ≠ 0 := by
  intro hz
  have hs := (tendsto_const_nhds (x := (b.basis i).val)).inner (𝕜 := ℝ)
    (hl.limit hc hb hr ht hu he)
  rw [hz,inner_zero_right] at hs
  apply hl.1
  refine tendsto_nhds_unique tendsto_const_nhds (hs.congr fun k => ?_)
  rw [← he k,← flow_symm hc hb (hr k),b.law i _ (hr k),
    real_inner_smul_left,real_inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
