module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Scale
import Mathlib.Tactic.Positivity

/-! Predictions on the entire lattice face converge to the magnetic
zero record. First discard distant observations for each compact test,
then bound its prediction by that in successively thinner boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery (location)
open Recovery.Plane.Transport
open Recovery.Plane (face face_le)
open Recovery.Plane.Footprint.Exterior.Grid (sites)
open Recovery.Plane.Footprint.Exterior.Remote (cut)
open Recovery.Plane.Footprint.Exterior (scaled)
open Recovery.Plane.Hole.Reduce (view)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Recovery.Cell (information)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Planar.Stress.Fixed.Gap.Report (Test)
open Opening.Shrink (ribbon window)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))

    (hS : IsRawField S) (h : Reheat.Realization S b a z μ) (hc : Guard.Corner)

omit [IsProbabilityMeasure ρ] in
private theorem projection_eq (i : ℕ) :
    (Recovery.Plane.Transport.record ρ (pulled_le (r.mesh i) face_le)).starProjection =
      (view (r.mesh i) (sites (a i) Set.univ)).starProjection := by
  congr 1
  change lpMeas ℝ ℝ (face.comap (π i)) 2 ρ =
    lpMeas ℝ ℝ ((information (sites (a i) Set.univ)).comap (π i)) 2 ρ
  rw [Shrink.all_sites]

private theorem below_window {x : Lp ℝ 2 μ.toMeasure} {v : ℕ → Lp ℝ 2 ρ}
    (hv : Tendsto v atTop (𝓝 (embed r.field x)))
    {δ : ℝ} (hδ : 0 < δ) (m k : ℕ)
    (hb : Transports ρ b μ π G (fun n => information (location (a n) ⁻¹' window m k))
      (info (window m k))) :
    ∀ᶠ n in atTop,
      ‖(view (r.mesh n) (sites (a n) (cut Set.univ m))).starProjection (v n)‖ ≤
        ‖(Recovery.Plane.Transport.record μ.toMeasure (info_le (ribbon k))).starProjection x‖ + δ := by
  have ht := germ_limit (J := ⟨_,hb.limit⟩) r hb hv
  filter_upwards [ht.norm.eventually_lt_const (lt_add_of_pos_right _ hδ)] with n hn
  rw [(embed r.field).norm_map] at hn
  refine (Shrink.smaller (A := view (r.mesh n) (sites (a n) (cut Set.univ m)))
    (B := Recovery.Plane.Transport.record ρ (pulled_le (r.mesh n) (hb.le n)))
    (lpMeas_mono _ (MeasurableSpace.comap_mono (Shrink.observed (a n) m k))) _).trans ?_
  exact hn.le.trans (add_le_add_left
    (Shrink.smaller (A := Recovery.Plane.Transport.record μ.toMeasure hb.limit)
      (B := Recovery.Plane.Transport.record μ.toMeasure (info_le (ribbon k)))
      (lpMeas_mono _ (info_mono (Shrink.within m k))) x) _)

include r hS h hc

private theorem upper_face {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ tests μ)
    (hb : ∀ m k, Transports ρ b μ π G (fun n => information (location (a n) ⁻¹' window m k))
      (info (window m k))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖(Recovery.Plane.Transport.record ρ (pulled_le (r.mesh n) face_le)).starProjection (embed r.field x)‖ ≤
      ‖(Recovery.Plane.Transport.record μ.toMeasure zeroRecord_le).starProjection x‖ + ε := by
  obtain ⟨Y,hY,he⟩ := hx
  obtain ⟨C,hC,hy⟩ := hY.bounded
  obtain ⟨N,hN,hP⟩ := Shrink.support (z := z) hS h.fine hY
  have hd : 0 < ε/4 := by positivity
  obtain ⟨m,hm⟩ := Exterior.Remote.gap hc h.fine h.mass Set.univ hN
    (sq_pos_of_pos (div_pos hd hC))
  let F n := Y ∘ Recovery.Strong.Mesh.field S (fun _ => z n) (a n)
  let v n := ((r.square hY).varying n).toLp _
  have he' n : ⇑(v n) =ᵐ[ρ] F n ∘ π n := ((r.square hY).varying n).coeFn_toLp
  have hv := (tendsto_iff he' (embedded r.field he)).mpr (r.square hY)
  refine Shrink.upper (W := fun n => view (r.mesh n) (sites (a n) (cut Set.univ m)))
    hv (Shrink.decreasing x) hε ?_ (fun k => below_window r hv hd m k (hb m k))
  filter_upwards [hP,hm] with n hn hi
  obtain ⟨P,hbox,hdep⟩ := hn
  have hf : Test (F n) C := ⟨hY.continuous.measurable.comp (r.measurable n),
    fun _ => by rw [← Real.norm_eq_abs]; exact hy _⟩
  rw [projection_eq r]
  exact scaled (r.mesh n) hC hd hf hdep (he' n) (hi P hbox)

theorem plane_of_box
    (hb : ∀ {D : Set (Point 2)}, Recovery.Block.Unit.Rectangular D →
      Transports ρ b μ π G (fun n => information (location (a n) ⁻¹' D)) (info D)) :
    Transports ρ b μ π G (fun _ => face) zeroRecord := by
  refine transports (J := ⟨zeroRecord,zeroRecord_le⟩) r (fun _ => face_le) ?_
  exact Shrink.limit (total μ) (fun _ hx => face_limit r hS h hx)
    (fun _ hx _ hε => upper_face r hS h hc hx (fun m k => hb (Shrink.rectangular m k)) hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
