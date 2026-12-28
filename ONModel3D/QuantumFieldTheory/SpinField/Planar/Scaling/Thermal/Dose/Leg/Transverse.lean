module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Minus

/-! The transverse dipole equality tests the unwanted magnetic
derivative directly. Its coefficient is nonzero by the two-point
slope, independently of the neutral endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

def Balanced (i : Fin 3) (x : Magnetic K Δ) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[>] 0,
    ⟪x,flow (magneticExtension K) Δ t (pole K Δ (location i))⟫_ℝ =
    ⟪x,flow (magneticExtension K) Δ t (pole K Δ (-location i))⟫_ℝ

variable (h : Geometry K Δ)
include h

theorem Geometry.axial_fixed (hy : y ∈ axial K Δ i) : flip K Δ i y = y := by
  rw [← h.flip_comp (pair_lt i).ne (pair_ne i).1.symm (pair_ne i).2.symm,
    axial_flip hy (pair_ne i).2,map_neg,axial_flip hy (pair_ne i).1,neg_neg]

theorem Geometry.component (i : Fin 3) (x y : Magnetic K Δ) :
    ⟪flip K Δ i x,y⟫_ℝ = ⟪x,flip K Δ i y⟫_ℝ := by
  simpa only [h.flip_twice] using h.flip_inner i x (flip K Δ i y)

theorem Geometry.balanced (h₀ : 0 < Δ) (hx : Balanced i x)
    (he : Eigen (magneticExtension K) Δ (Δ+1) y) (hs : axial K Δ i ≤ sector (Δ+1) y) :
    ⟪x,y⟫_ℝ = 0 := by
  let z := pole K Δ (location i) - pole K Δ (-location i)
  have hl := Leg.limit h.conformal h.bounded he (by positivity) (hs (h.pole_axial i))
  have hs' := tendsto_nhds_unique (h.slope (pole_ne i) (pole_inside i))
    ((tendsto_const_nhds (x := pole K Δ (location i))).inner (𝕜 := ℝ) hl)
  have hn : ⟪z,y⟫_ℝ ≠ 0 := by
    rw [real_inner_smul_right,pole_radius] at hs'
    intro hz
    rw [show ⟪pole K Δ (location i) - pole K Δ (-location i),y⟫_ℝ = 0 from hz,zero_mul] at hs'
    exact (show 0 < 4 * Δ * Real.exp (-1/2) ^ 2 by positivity).ne' hs'
  have hz : Tendsto (fun t => ⟪x,normalized (magneticExtension K) Δ (Δ+1) t z⟫_ℝ)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with t ht
    rw [normalized,smul_apply,real_inner_smul_right]
    unfold z
    rw [map_sub,inner_sub_right,ht,sub_self,mul_zero]
  have hr := tendsto_nhds_unique ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) hl) hz
  rw [real_inner_smul_right] at hr
  exact (mul_eq_zero.mp hr).resolve_left hn

theorem Geometry.filtered {v w : Magnetic K Δ} (h₀ : 0 < Δ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : x ∈ realSpan K Δ) (hp : Balanced k x)
    (hv : Eigen (magneticExtension K) Δ (Δ+1) v) (hs : axial K Δ j ≤ sector (Δ+1) v)
    (hw : w ∈ axial K Δ k) (he : Eigen (magneticExtension K) Δ (Δ+1) w)
    (hr : axial K Δ k ≤ sector (Δ+1) w) :
    deviation i x ∈ sector (Δ+1) v := by
  let y := deviation i x
  obtain ⟨ha,hb⟩ := h.split hij hik hjk (h.deviation_mem hx i) (h.odd i x)
  have hz : ⟪mean k y,w⟫_ℝ = 0 := by
    rw [mean,real_inner_smul_left,inner_add_left,h.component,h.axial_fixed hw]
    unfold y
    rw [deviation,real_inner_smul_left,inner_sub_left,h.component,axial_flip hw hik.symm,
      inner_neg_right,h.balanced h₀ hp he hr]
    ring
  have hm : mean k y ∈ (Band (magneticExtension K) Δ (Δ+1))ᗮ := by
    have hh : mean k y - ⟪mean k y,w⟫_ℝ • w ∈ (Band (magneticExtension K) Δ (Δ+1))ᗮ := hr hb
    rwa [hz,zero_smul,sub_zero] at hh
  have hn : mean k y ∈ sector (Δ+1) v := by
    change mean k y - ⟪mean k y,v⟫_ℝ • v ∈ (Band (magneticExtension K) Δ (Δ+1))ᗮ
    rw [real_inner_comm,hm v hv.band,zero_smul,sub_zero]
    exact hm
  change y ∈ sector (Δ+1) v
  rw [← assemble k y]
  exact Submodule.add_mem _ hn (hs ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
