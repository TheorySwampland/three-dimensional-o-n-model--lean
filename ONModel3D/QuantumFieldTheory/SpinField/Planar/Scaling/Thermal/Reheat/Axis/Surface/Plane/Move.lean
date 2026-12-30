module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Relocate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Integral

/-! A moving lattice displacement with a limiting physical position
gives a second coupling of exactly the same varying row laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Critical QFTInfra.Foundation
open Recovery.Separation.Transfer (Square)
open Selection.Letter.Packet.Field.Annulus (move)

open Recovery.Strong
open Recovery (location)
open Recovery.Plane.Embedding (vary translate_field)
open Heated.Exterior.Joint (continuous_transport moving)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {S : LatticeFamily} {b : ℕ → Band}
    {a z : ℕ → Spacing} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

include r h in
theorem shifting_eval
    {v : ℕ → Point 2} {x : Point 2} (hv : Tendsto v atTop (𝓝 x)) (f : SpinTest 2) :
    TendstoInMeasure ρ (fun n ξ => move (v n) (Mesh.field S (fun _ => z n) (a n) (π n ξ)) f)
      atTop (fun ξ => move x (G ξ) f) := by
  let e (y : Point 2) (ω : Field 2) := min 1 (dist (move y ω f) (move x ω f))

  have hc : Continuous (fun p : Field 2 × Point 2 => e p.2 p.1) :=
    continuous_const.min (((continuous_eval_const f).comp
      (continuous_transport.comp continuous_swap)).dist
      ((continuous_eval_const f).comp
        (continuous_transport.comp (continuous_const.prodMk continuous_fst))))
  have hm (y : Point 2) : Measurable (e y) :=
    (hc.comp (continuous_id.prodMk (continuous_const (y := y)))).measurable
  have he (y : Point 2) (ω : Field 2) : ‖e y ω‖ ≤ 1 :=
    (Real.norm_of_nonneg (le_min zero_le_one dist_nonneg)).trans_le (min_le_left _ _)
  have ht := moving h.field.1 hv (F := e) hc he
  have hz : (∫ ω, e x ω ∂Q.toMeasure) = 0 := by simp [e]
  rw [hz] at ht
  refine vary (v := fun n ξ => move x (Mesh.field S (fun _ => z n) (a n) (π n ξ)) f)
    (r.limit (f.compSubConstCLM ℝ x)) (fun n =>
      (hm (v n)).comp ((r.measurable n).comp (r.mesh n).measurable)) ?_
  refine ht.congr fun n => ?_
  have hmap : ρ.map (Mesh.field S (fun _ => z n) (a n) ∘ π n) = (law (XY.freeState (b n)) S (fun _ => z n) (a n)).toMeasure := by
    rw [← Measure.map_map (r.measurable n) (r.mesh n).measurable,(r.mesh n).map_eq]
    rfl
  rw [← hmap,integral_map ((r.measurable n).comp (r.mesh n).measurable).aemeasurable
    (hm (v n)).aestronglyMeasurable]
  rfl

variable {u : ℕ → Site} {v : Point 2}

include r hS h

theorem shifted (hv : Tendsto (fun n => location (a n) (u n)) atTop (𝓝 v)) :
    Surface.Realization ρ b Q (fun n => shift (u n) ∘ π n) (move v ∘ G)
      (fun n => Mesh.field S (fun _ => z n) (a n)) := by
  refine ⟨fun n => (shift_preserves (b n) (u n)).comp (r.mesh n),
    (Surface.stationary hS ⟨b,a,z,h⟩ v).comp r.field,r.measurable,fun f => ?_⟩
  simp only [Function.comp_apply,translate_field hS]
  exact shifting_eval r h hv f

theorem translate_square (hv : Tendsto (fun n => location (a n) (u n)) atTop (𝓝 v))
    {Z : ℕ → Config → ℝ} {X : Field 2 → ℝ}
    (hz : ∀ n, MemLp (Z n) 2 (XY.freeState (b n)).toMeasure) (hx : MemLp X 2 Q.toMeasure)
    (hs : Square ρ (fun n => Z n ∘ π n) (X ∘ G)) :
    Square ρ (fun n ξ => Z n (shift (u n) (π n ξ))) (fun ξ => X (move v (G ξ))) :=
  relocate_square r (shifted r hS h hv) hz hx hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
