module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Span.Capture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Packet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
import Mathlib.Tactic.FieldSimp

/-! Approximate a small point word by a smooth window outside the
unit sphere. A norm estimate on a rescaled finite table then transfers
to its outward reading on the physical screen. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Stress
open Letter.Packet.Field
open Letter.Packet.Field.Plane
open Speed.Depth.Radial.Magnetic.Spin (Unity.mesh)
open QFTInfra.Foundation
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (Good state inv_injective inv_radius inv_twice)
open Stress.Shear.Positive (outside)
open Stress.Shear.Net.Window (Atom raw reflected radial interior_of_valid)
open Stress.Multiple.Expansion.Window (Block unitWidth)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m k : ℕ} {x : Config 2 k} {ε : ℝ}

private theorem normalized_probe (y : Point 2) {d : ℝ} (hd : 0 < d) :
    ∃ f : RealTest, (∀ z ∈ tsupport ⇑f, dist z y < d) ∧ (∀ z, 0 ≤ f z) ∧
      (∫ z, f z) = 1 := by
  obtain ⟨g, hg⟩ := Stress.Fixed.Construction.Response.exists_probe y hd
  let c := (∫ z, g z)⁻¹
  have hm : 0 < ∫ z, g z :=
    g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg.compact hg.nonneg hg.center
  refine ⟨c • g, ?_, ?_, ?_⟩
  · intro z hz
    exact hg.support z (tsupport_smul_subset_right (fun _ => c) ⇑g hz)
  · intro z
    exact mul_nonneg (inv_nonneg.mpr hm.le) (hg.nonneg z)
  · change (∫ z, c * g z) = 1
    rw [integral_const_mul, inv_mul_cancel₀ hm.ne']

private theorem screen_mesh (N : ℕ) :
    Dilation.mesh (Unity.mesh N) (screen N) = unitWidth := by
  apply Subtype.ext
  change (1 / (2 * (N : ℝ) + 1)) * (2 * (N : ℝ) + 1) = 1
  exact div_mul_cancel₀ 1 (by positivity)

theorem outside_word (v : Model Q Δ m A) (l : Fin k → Fin 2) (hx : Good x)
    (hs : ∀ i, radius (x i) < 1/4) (he : 0 < ε) :
    ∃ (f : Fin k → RealTest) (c δ : ℝ), 0 < δ ∧
      (∀ i, HasCompactSupport ⇑(f i) ∧ ∀ y ∈ tsupport ⇑(f i), 2 < radius y) ∧
      ∀ (N : ℕ) (S : Finset Site) (hS : Low.distant (screen N) S) (g : (↥S → A) → ℝ),
        ‖Vertex.place v.system 0 (Unity.mesh N) ((Low.support v hS g).choose.toLp _) -
          raw v.system.regular.products (Block.mk k l f)‖ < δ →
        ‖c • Radial.outward v.system 0 (screen N) ⟨_, (Low.support v hS g).choose_spec⟩ -
          state (magneticExtension (normalizedKernel Q)) Δ l x‖ < ε := by
  let y := inversion ∘ x
  have hy : Function.Injective y := inv_injective.comp hx.1
  have hf (j) : 2 < radius (y j) := by
    change 2 < radius (inversion (x j))
    rw [inv_radius (hx.2.1 j), lt_inv_comm₀ (by norm_num) (Geometry.radius_pos (hx.2.1 j))]
    exact (hs j).trans (by norm_num)
  let c := ∏ j, radius (x j) ^ (2 * Δ)
  have hc : 0 < c := Finset.prod_pos fun j _ =>
    Real.rpow_pos_of_pos (Geometry.radius_pos (hx.2.1 j)) _
  have hv : outside (normalizedKernel Q) Δ l y =
      c • state (magneticExtension (normalizedKernel Q)) Δ l x := by
    have hi : inversion ∘ y = x := funext fun j => inv_twice _
    rw [outside, hi]
    simp only [y, Function.comp_apply, inv_twice, c]
  let δ := c * ε / 2
  have hδ : 0 < δ := half_pos (mul_pos hc he)
  obtain ⟨d, hd, happrox⟩ := Low.Window.Outer.approximate v.system.geometry.conformal l hy
    (fun j => (show (1 : ℝ) < 2 by norm_num).trans (hf j)) hδ
  have hnear (j : Fin k) : ∃ r > (0 : ℝ), Metric.ball (y j) r ⊆
      {z : Point 2 | 2 < radius z} :=
    Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const Geometry.continuous_radius).mem_nhds (hf j))
  choose r hr hremote using hnear
  choose f hloc hnon hmass using fun j => normalized_probe (y j) (lt_min hd (hr j))
  obtain ⟨ha, ha'⟩ := happrox f
    (fun i z hz => ((hloc i z hz).trans_le (min_le_left _ _)).le) hnon hmass
  rw [hv] at ha'
  let a : Block := Block.mk k l f
  let b : Atom := ⟨a.invert Δ, interior_of_valid (ha.valid Δ)⟩
  refine ⟨f, c⁻¹, δ, hδ, fun j => ⟨ha.compact j, fun z hz =>
    hremote j (Metric.mem_ball.mpr ((hloc j z hz).trans_le (min_le_right _ _)))⟩, ?_⟩
  intro N S hS g hclose
  let R := screen N
  let W : Radial.exterior v.system 0 R := ⟨_, (Low.support v hS g).choose_spec⟩
  let E : Radial.exterior v.system 0 R :=
    ⟨reflected v.system.regular.products Δ 0 R b,
      subset_closure (Submodule.subset_span (Set.mem_range_self b))⟩
  have hE : Vertex.place v.system 0 (Unity.mesh N) E.val =
      raw v.system.regular.products a := by
    change Vertex.place v.system 0 (Unity.mesh N)
      (raw v.system.regular.products (((a.invert Δ).invert Δ).place Δ R 0)) = _
    rw [Block.invert_twice ha.good, ← Vertex.place_raw v.system 0 R a, Vertex.compose_scale,
      show Dilation.mesh (Unity.mesh N) R = unitWidth from screen_mesh N,
      Vertex.place_raw, Block.place_id]
  have hphys : ‖W.val - E.val‖ < δ := by
    rw [← (Vertex.place v.system 0 (Unity.mesh N)).norm_map, map_sub, hE]
    exact hclose
  have hread : ‖Radial.outward v.system 0 R W - radial (normalizedKernel Q) Δ b.val‖ < δ := by
    rw [← Low.Window.Outer.outward_single v.system R E b rfl, ← map_sub]
    exact (Radial.outward_norm v.system 0 R (W - E)).trans_lt hphys
  have htot : ‖Radial.outward v.system 0 R W -
      c • state (magneticExtension (normalizedKernel Q)) Δ l x‖ < c * ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (radial (normalizedKernel Q) Δ b.val) _).trans_lt
      (show _ < c * ε by linarith only [hread, ha', show 2 * δ = c * ε by dsimp [δ]; ring])
  have ht := (inv_mul_lt_iff₀ hc).mpr htot
  rwa [← Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← norm_smul, smul_sub,
    inv_smul_smul₀ hc.ne'] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
