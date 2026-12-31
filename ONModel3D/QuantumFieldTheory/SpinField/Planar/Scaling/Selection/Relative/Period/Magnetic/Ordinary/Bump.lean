module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Approximate
public import NonzeroQFT.RegularityBump

/-! The central spin is approximated in radial Hilbert norm by
positive windows of mass one, with arbitrarily small support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical QFTInfra.Foundation Stress
open Filter MeasureTheory Metric
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field
open Stress.Insertion.Radial (Good flow_vector orbit scaled energy)
open Stress.Multiple.Expansion.Window (Valid window)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest configBump configBump_support
    configBump_mass configBump_integrable configBump_nonneg)
open scoped Topology

variable {Q : FieldLaw 2} {Δ δ ε : ℝ} (w : Radial.System Q Δ)

local notation "K" => normalizedKernel Q
local notation "G" => magneticExtension (normalizedKernel Q)

open Stress.Fusion.Odd
open Stress.Insertion.Radial (state)

include w in
private theorem approach (i : Fin 2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ x : Config 2 1, Good x ∧ dist (x 0) 0 < δ ∧
      dist (state G Δ (fun _ => i) x) (Magnet.state K Δ i) < ε := by
  have ht : Tendsto (fun t : ℝ => t • Magnet.center) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,zero_smul] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).smul (tendsto_const_nhds (x := Magnet.center))
  obtain ⟨t,hu,hd,he⟩ := (Layer.eventually_unit.and ((Metric.tendsto_nhds.mp ht δ hδ).and
    (Metric.tendsto_nhds.mp (w.geometry.limit i) ε hε))).exists
  refine ⟨t • (Magnet.leg i).point,(Magnet.leg i).good.shrink hu.1 hu.2,hd,?_⟩
  rw [Magnet.approach,Layer.normalized,_root_.smul_apply,Magnet.base,
    flow_vector w.geometry.conformal w.geometry.bounded hu,orbit,scaled,energy] at he
  change dist ((t^Δ)⁻¹ • ((t^Δ)^1 • state G Δ (fun _ => i) (t • (Magnet.leg i).point)))
    (Magnet.state K Δ i) < ε at he
  rwa [pow_one,inv_smul_smul₀ (Real.rpow_pos_of_pos hu.1 _).ne'] at he

include w in
theorem bump (i : Fin 2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ f : Fin 1 → RealTest, Valid f ∧ (∀ y, 0 ≤ f 0 y) ∧ (∫ y, f 0 y) = 1 ∧
      (∀ y ∈ tsupport ⇑(f 0), dist y 0 < δ) ∧
      dist (window G Δ (fun _ => i) f) (Magnet.state K Δ i) < ε := by
  obtain ⟨x,hx,hd,hx'⟩ := approach w i hδ (half_pos hε)
  obtain ⟨r,hr,hb⟩ := Low.Window.approximate w.geometry.conformal
    (fun _ => i) hx (half_pos hε)
  let a := min r ((δ - dist (x 0) 0)/2)
  have ha : 0 < a := lt_min hr (half_pos (sub_pos.mpr hd))
  let f (j : Fin 1) := unitBumpTest (x j) a ha
  have hf (j) := isUnitBumpAt_unitBumpTest (x j) a ha
  have hw (j) (y) (hy : y ∈ tsupport ⇑(f j)) : dist y (x j) ≤ a :=
    mem_closedBall.mp (closure_minimal (hf j).support isClosed_closedBall hy)
  obtain ⟨hv,hv'⟩ := hb f (fun j y hy => (hw j y hy).trans (min_le_left _ _))
    (fun j => (hf j).nonneg) (fun j => (hf j).mass)
  refine ⟨f,hv,(hf 0).nonneg,(hf 0).mass,?_,?_⟩
  · intro y hy
    linarith only [dist_triangle y (x 0) 0,hw 0 y hy,hd,
      show a ≤ (δ - dist (x 0) 0)/2 from min_le_right ..]
  rw [← dist_eq_norm] at hv'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hv' hx').trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
