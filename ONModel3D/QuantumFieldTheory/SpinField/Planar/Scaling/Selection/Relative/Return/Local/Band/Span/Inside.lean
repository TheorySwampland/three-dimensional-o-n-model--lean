module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Span.Capture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Approximate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Approximate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact magnetic word on the unit scale tests the interior letter
reading. The letter ball is slightly larger than the inverse mesh,
so the radial flow between those apertures tends to the identity. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical MeasureTheory Reference Stress Filter QFTInfra.Foundation
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (place)
open Speed.Depth.Radial.Magnetic.Spin.Unity (mesh)
open Stress.Insertion.Radial (Good state energy flow UnitRadius state_smooth flow_state flow_contract)
open Stress.Multiple.Expansion.Window (Block Valid window placeTest placeTest_comp)
open Stress.Shear.Net.Window (Atom raw interior_of_valid radial_eq)
open Equator.Rigid (normalizedKernel)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m k : ℕ} (v : Model Q Δ m A)
    {x : Config 2 k} {ε : ℝ}

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "radius" => Critical.Interaction.radius

private def ratio (N : ℕ) : Spacing :=
  ⟨(screen N).val/(Model.ball N).val,div_pos (screen N).property (Model.ball N).property⟩

private theorem aperture (N : ℕ) : (screen N).val ≤ (Model.ball N).val := by
  change 2*(N:ℝ)+1 ≤ 2*((N:ℝ)+1)
  linarith

private theorem ratio_unit (N : ℕ) : UnitRadius (ratio N).val :=
  ⟨(ratio N).property,(div_le_one (Model.ball N).property).mpr (aperture N)⟩

private theorem ratio_tendsto : Tendsto (fun N => (ratio N).val) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((1:ℝ)/2))
  rw [mul_zero,sub_zero] at h
  refine h.congr fun N => ?_
  change 1 - 1/2 * (1/((N:ℝ)+1)) = (2*(N:ℝ)+1)/(2*((N:ℝ)+1))
  have hn : (0:ℝ) < (N:ℝ)+1 := by positivity
  field_simp
  ring

include v in
private theorem flow_limit (l : Fin k → Fin 2) (hx : Good x) :
    Tendsto (fun N => flow G Δ (ratio N).val (state G Δ l x)) atTop (𝓝 (state G Δ l x)) := by
  have ha : Tendsto (fun N => (ratio N).val • x) atTop (𝓝 x) := by
    simpa only [one_smul] using ratio_tendsto.smul_const x
  have hb := (state_smooth v.system.geometry.conformal l hx).continuousAt.tendsto.comp ha
  have hc : Tendsto (fun N => energy Δ k (ratio N).val) atTop (𝓝 1) := by
    simpa only [energy,Real.one_rpow,one_pow] using
      (ratio_tendsto.rpow_const (p := Δ) (Or.inl one_ne_zero)).pow k
  have hd := hc.smul hb
  rw [one_smul] at hd
  exact hd.congr fun N => (flow_state v.system.geometry.conformal
    v.system.geometry.bounded (ratio_unit N) l hx).symm

private theorem inside_at_mesh (N : ℕ) (a : Atom) :
    place v.system 0 (mesh N) (Plane.Vertex.inside v.system (screen N) a).val =
      raw v.system.regular.products a.val := by
  have hs : Multiple.Expansion.Window.width (mesh N) (screen N) = Plane.Vertex.unit := by
    apply Subtype.ext
    change (1/(2*(N:ℝ)+1))*(2*(N:ℝ)+1) = 1
    exact div_mul_cancel₀ _ (show (2*(N:ℝ)+1) ≠ 0 by positivity)
  change place v.system 0 (mesh N) (raw v.system.regular.products (a.val.place Δ (screen N) 0)) = _
  rw [Plane.Vertex.place_raw]
  congr 1
  calc
    _ = a.val.place Δ (Multiple.Expansion.Window.width (mesh N) (screen N)) 0 := by
      refine congrArg (fun f => Block.mk a.val.n a.val.l f) (funext fun i => ?_)
      change placeTest Δ (mesh N) 0 (placeTest Δ (screen N) 0 (a.val.f i)) =
        placeTest Δ (Multiple.Expansion.Window.width (mesh N) (screen N)) 0 (a.val.f i)
      simpa only [smul_zero,add_zero] using
        placeTest_comp Δ (mesh N) (screen N) 0 0 (a.val.f i)
    _ = _ := by rw [hs]; exact Block.place_id _ _

include v in
private theorem window_small (l : Fin k → Fin 2) (hx : Good x)
    (hs : ∀ i, radius (x i) < 1/4) (he : 0 < ε) :
    ∃ f : Fin k → RealTest, Valid f ∧
      (∀ i y, y ∈ tsupport ⇑(f i) → radius y < 1/3) ∧
      ‖window G Δ l f - state G Δ l x‖ < ε := by
  obtain ⟨δ,hδ,h⟩ := Low.Window.approximate v.system.geometry.conformal l hx he
  have hsmall (i : Fin k) : {y : Point 2 | radius y < 1/3} ∈ 𝓝 (x i) := by
    have hc : Continuous (fun y : Point 2 => radius y) := by
      simpa only [Geometry.interaction_radius] using Geometry.continuous_radius
    exact hc.continuousAt.tendsto (gt_mem_nhds ((hs i).trans (by norm_num)))
  choose r hr hsub using fun i => Metric.nhds_basis_closedBall.mem_iff.mp (hsmall i)
  let b (i : Fin k) := min δ (r i)
  have hb (i) : 0 < b i := lt_min hδ (hr i)
  let f (i : Fin k) := unitBumpTest (x i) (b i) (hb i)
  have hf (i) := isUnitBumpAt_unitBumpTest (x i) (b i) (hb i)
  have hmem (i) : tsupport ⇑(f i) ⊆ Metric.closedBall (x i) (b i) :=
    closure_minimal (hf i).support Metric.isClosed_closedBall
  obtain ⟨hv,hw⟩ := h f (fun i y hy => (Metric.mem_closedBall.mp (hmem i hy)).trans
    (min_le_left ..)) (fun i => (hf i).nonneg) (fun i => (hf i).mass)
  exact ⟨f,hv,fun i y hy => hsub i ((Metric.closedBall_subset_closedBall (min_le_right ..))
    (hmem i hy)),hw⟩

set_option maxHeartbeats 500000 in
theorem inside_word (l : Fin k → Fin 2) (hx : Good x)
    (hs : ∀ i, radius (x i) < 1/4) (he : 0 < ε) :
    ∃ (f : Fin k → RealTest) (δ : ℝ), 0 < δ ∧
      (∀ i, HasCompactSupport (f i) ∧ ∀ y ∈ tsupport ⇑(f i), radius y < 1/3) ∧
      ∀ᶠ N in atTop, ∀ (g : (↥(box N) → A) → ℝ),
        ‖place v.system 0 (mesh N) ((v.cylinder g).vector v.system).val -
          raw v.system.regular.products (Block.mk k l f)‖ < δ →
        ‖(v.cylinder g).read v.system - state G Δ l x‖ < ε := by
  obtain ⟨f,hvalid,hsmall,hf⟩ := window_small v l hx hs (show 0 < ε/3 by positivity)
  let a : Atom := ⟨Block.mk k l f,interior_of_valid hvalid⟩
  let z := state G Δ l x
  refine ⟨f,ε/3,by positivity,fun i => ⟨hvalid.compact i,hsmall i⟩,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (flow_limit v l hx) (ε/3)
    (show 0 < ε/3 by positivity)] with N hflow g hg
  rw [dist_eq_norm] at hflow
  let P := Plane.Vertex.inside v.system (screen N) a
  let P' : Radial.interior Q 0 (Model.ball N) :=
    ⟨P.val,Stress.Shear.Net.Law.localSpace_mono _ _ (aperture N) P.property⟩
  let X := (v.cylinder g).vector v.system
  have hclose : ‖X-P'‖ < ε/3 := by
    change ‖X.val-P'.val‖ < ε/3
    rw [← (place v.system 0 (mesh N)).norm_map (X.val-P'.val),map_sub]
    exact (by simpa only [X,P',P,inside_at_mesh v N a] using hg)
  have hrad : Radial.inward v.system 0 (Model.ball N) P' =
      flow G Δ (ratio N).val (window G Δ l f) := by
    have hr : (screen N).val = (Model.ball N).val * (ratio N).val :=
      (mul_div_cancel₀ _ (Model.ball N).property.ne').symm
    have hh := Radial.nested v.system 0 hr (ratio_unit N).2 P
    change Radial.inward v.system 0 (Model.ball N) P' =
      flow G Δ (ratio N).val (Radial.inward v.system 0 (screen N) P) at hh
    rwa [Plane.Vertex.read_inside,Plane.Vertex.atom,
      radial_eq v.system.geometry.conformal (show a.val.valid from hvalid)] at hh
  let L := Radial.inward v.system 0 (Model.ball N)
  let U := flow G Δ (ratio N).val
  have hL : ‖L X-L P'‖ < ε/3 := by
    rw [← map_sub]
    exact (Radial.inward_norm v.system 0 (Model.ball N) (X-P')).trans_lt hclose
  have hU : ‖U (window G Δ l f)-U z‖ < ε/3 := by
    rw [← map_sub]
    exact (flow_contract v.system.geometry.conformal v.system.geometry.bounded (ratio_unit N)
      (window G Δ l f-z)).trans_lt hf
  change ‖L X-z‖ < ε
  have hbound : ‖L X-z‖ ≤ ‖L X-L P'‖ + (‖L P'-U z‖ + ‖U z-z‖) := by
    calc
      _ ≤ ‖L X-L P'‖ + ‖L P'-z‖ := by
        simpa only [dist_eq_norm] using dist_triangle (L X) (L P') z
      _ ≤ _ := by
        have h : ‖L P'-z‖ ≤ ‖L P'-U z‖ + ‖U z-z‖ := by
          simpa only [dist_eq_norm] using dist_triangle (L P') (U z) z
        exact add_le_add le_rfl h
  change L P' = U (window G Δ l f) at hrad
  rw [hrad] at hL hbound
  change ‖U z-z‖ < ε/3 at hflow
  exact hbound.trans_lt (by linarith only [hL,hU,hflow])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
