module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! Only the central reading can meet the annular region.
The translated tests of all other letters have compact support in
the exterior, even when the annulus is near a cell face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Reference MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior (core information information_mono)
open Recovery.Strong.Magnetic (info info_le le_exterior)
open Critical.Interaction (radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {W : Reader A} {a δ u : ℝ}
    {x : Point 2} {H Y : Field 2 → ℝ}

theorem separated (hu : a + 2*δ < u) (hub : u < 1/2) (hd : 0 < δ)
    (hx : ‖x‖ ≤ 1/2) {i : Site} (hi : i ≠ 0) :
    a + δ ≤ ‖embed i - x‖ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
  have hh : 1 ≤ ‖embed i‖ := by
    rw [embed_norm]
    refine le_trans ?_ (norm_le_pi_norm i k)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (show i k ≠ 0 from hk)
  linarith only [hu,hub,hd,hx,hh,norm_le_norm_sub_add (embed i) x]

theorem reader_beyond (hw : Inside W a) (i : Site) (hi : a + δ ≤ ‖embed i - x‖) (b : A) :
    Measurable[info (beyond x δ)] (fun ω => (W.sensor.read ω i).mass b) := by
  suffices h : @Measurable (Field 2) (Field 2) (info (beyond x δ)) (information (core a))
      (fun ω => ω.comp (Reference.translate i)) from (hw b).comp h
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (beyond x δ)
  apply Measurable.of_eval
  intro f
  let F := Reference.translate i f.val
  have hs : Function.support ⇑F ⊆ Metric.closedBall (embed i) a := by
    intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact le_of_not_gt fun h => hy (f.property (y - embed i) h.not_ge)
  refine Recovery.Strong.Magnetic.evaluate
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (embed i) a) hs)
    ((closure_minimal hs Metric.isClosed_closedBall).trans ?_)
  intro y hy
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hy
  change δ ≤ radius (y-x)
  refine le_trans ?_ (Collision.norm_le_radius (y-x))
  linarith only [hi,hy,norm_sub_le_norm_sub_add_norm_sub (embed i) y x]

theorem band_inside (hu : a + 2*δ < u) (hx : ‖x‖ ≤ a + δ) :
    band x δ ⊆ core u := by
  intro y hy
  have hr : radius (y-x) < δ := hy.2
  change ‖y‖ ≤ u
  linarith only [hu,hx,hr,Collision.norm_le_radius (y-x),norm_le_norm_sub_add y x]

theorem within_inside (hu : a + 2*δ < u) (hd : 0 < δ) (hx : ‖x‖ ≤ a + δ) :
    within x δ ⊆ core u := by
  intro y hy
  change radius (y-x) ≤ δ/2 at hy
  change ‖y‖ ≤ u
  linarith only [hu,hx,hd,hy,Collision.norm_le_radius (y-x),norm_le_norm_sub_add y x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
