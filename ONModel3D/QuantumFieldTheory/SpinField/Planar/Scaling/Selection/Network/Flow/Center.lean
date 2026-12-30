module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Limit
import Mathlib.Tactic.Positivity

/-! The magnetic point at the center is the radial limit of a single leg.
Its correlations with outer words are given by the same radial pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open Critical.Interaction (Kernel)
open Mobius (Table sphere Ball Inner Outer)
open Mobius.Table
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius Good)
open Stress.Fusion.Odd
open Filter MvPolynomial
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Y : Table}

theorem leg_clean {U : Set (Point 2)} {z : Point 2} (i : Fin 2) (hz : z ∈ U) :
    (X (i,z) : Table) ∈ Clean U := by
  have h := clean_monic (fun _ : Fin 1 => i) (x := fun _ => z)
    (Function.injective_of_subsingleton _) (fun _ => hz)
  rwa [monic,Fin.prod_univ_one] at h

theorem point_state (h : Thermal.Dose.Leg.Geometry K Δ) (i : Fin 2) :
    state K Δ (X (i,Magnet.center)) = Magnet.base K Δ i := by
  let l : Fin 1 → Fin 2 := fun _ => i
  let x : Fin 1 → Point 2 := fun _ => Magnet.center
  have hx : Magnet.center ∈ Inner 0 1 :=
    ⟨Magnet.center_nonzero,by rw [sub_zero]; exact Magnet.center_inside⟩
  obtain ⟨s,e,hs,hi,he⟩ := monic_word l (Function.injective_of_subsingleton x)
  have hu : ∀ v ∈ s, v.2 ∈ Inner 0 1 := by
    intro v hv
    obtain ⟨j,hj⟩ := e.surjective ⟨v,hv⟩
    have hh := he j
    rw [hj] at hh
    change v = (l j,x j) at hh
    rw [hh]
    exact hx
  have hb := state_enum h.conformal hu hi e
  simp only [he] at hb
  rw [← show monic l x = X (i,Magnet.center) by rw [monic,Fin.prod_univ_one],hs,← hb]
  exact (Stress.Insertion.Radial.vector_eq_state _ _ (Magnet.leg i)).symm

theorem state_approach (h : Thermal.Dose.Leg.Geometry K Δ) (i : Fin 2) (ht : UnitRadius t) :
    state K Δ (X (i,t • Magnet.center)) = Magnet.approach K Δ i t := by
  have hx : Magnet.center ∈ Inner 0 1 :=
    ⟨Magnet.center_nonzero,by rw [sub_zero]; exact Magnet.center_inside⟩
  have hv := state_stretch h.conformal h.bounded ht (leg_clean i hx)
  rw [stretch,push_X,← smul_eq_C_mul,map_smul,point_state h] at hv
  rw [Magnet.approach,Layer.normalized,_root_.smul_apply,← hv,
    inv_smul_smul₀ (Real.rpow_pos_of_pos ht.1 _).ne']

theorem inner_center (h : Thermal.Dose.Leg.Geometry K Δ) (i : Fin 2) (hY : Y ∈ Clean (Inner 0 1)) :
    ⟪state K Δ Y,Magnet.state K Δ i⟫_ℝ =
      value K (act Δ (sphere 0 1 one_pos) Y * X (i,0)) := by
  have hp : Tendsto (fun t : ℝ => t • Magnet.center) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul] using ht.smul (tendsto_const_nhds (x := Magnet.center))
  have hl : Converges (𝓝[>] (0:ℝ)) (fun t => X (i,t • Magnet.center)) (X (i,0)) (Ball 0 1) := by
    simpa only [Real.one_rpow,one_smul] using Converges.leg i hp
      (tendsto_const_nhds (x := (1:ℝ))) (tendsto_const_nhds (x := Δ)) one_pos
  have ho := Converges.outer (l := 𝓝[>] (0:ℝ)) (Δ := fun _ => Δ) (Δ₀ := Δ) tendsto_const_nhds hY
  have hd : Disjoint (Outer 0 1) (Ball 0 1) :=
    Set.disjoint_left.mpr fun z hx hy =>
      lt_asymm (show 1 < radius (z-0) from hx) (show radius (z-0) < 1 from hy)
  have hc := (ho.mul hl hd).value (K := fun _ => K)
    (fun n j _ y hy ht => (h.continuous n j y hy).tendsto.comp ht)
    (fun _ => symmetric h.conformal) (symmetric h.conformal)
  have hv : Tendsto (fun t => ⟪state K Δ Y,Magnet.approach K Δ i t⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪state K Δ Y,Magnet.state K Δ i⟫_ℝ) :=
    tendsto_const_nhds.inner (𝕜 := ℝ) (h.limit i)
  refine tendsto_nhds_unique (hv.congr' ?_) hc
  filter_upwards [Layer.eventually_unit] with t ht
  have ht' : t • Magnet.center ∈ Inner 0 1 := by
    refine ⟨smul_ne_zero ht.1.ne' Magnet.center_nonzero,?_⟩
    rw [sub_zero,Stress.Geometry.radius_smul ht.1.le]
    exact (mul_le_of_le_one_left (Mobius.radius_nonneg _) ht.2).trans_lt Magnet.center_inside
  rw [← state_approach h i ht,inner_state h.conformal hY (leg_clean i ht')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
