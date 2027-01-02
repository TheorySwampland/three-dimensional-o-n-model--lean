module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer

/-! The finite selector of the tail keeps exactly its designated inner pattern. The bare symbol selects the empty hull before the first exterior cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Time (Margin extent)
open Flow.Room (Ample)
open QFTInfra.Foundation (Point)
open Real (exp log)
open scoped Topology Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2048

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {δ θ : ℝ} {α u : Wide}

variable (a : Ample F N F.bound) (hf : Flow.Fit F)
    (h : Margin F δ) (s : F.Solvable ι N r o V)
local notation "D₁" => Time.density s h.unit h.arm
local notation "τ₀" => Time.discount F δ

open Network.Flow (Weight)
variable (T : F.Tables) (u : Wide) (n : ℤ)
include a hf

theorem tail_slot (d : Fin F.ends.count) (i : Fin r) :
    Touch.Halo.slot (Exterior.tail h s) T u n (d,i) = trace T u n (D₁) N (some d) i := by
  change Touch.Halo.slot (h.tail N (D₁) rfl) T u n (d,i) = _
  unfold Margin.tail
  erw [Touch.Halo.slot_added]
  have he (b : Fin F.ends.count) :
      Weight.trim (Weight.one : Weight (Fin F.ends.count × Fin r)) Weight.one
        (fun p => if p.1 = b then 1 else 0) F.bound (d,i) =
        if d = b then 1 else 0 := by
    apply Weight.trim_eq
    apply Flow.Room.same_weight
    by_cases hd : d = b
    · rw [ite_eq_left hd,abs_one]
      exact a.bounds.one
    · rw [ite_eq_right hd,abs_zero]
      exact F.bound_nonneg
  rw [Finset.sum_eq_single d]
  · erw [Touch.Halo.slot_scale,Touch.Halo.slot_finite,Touch.Halo.slot_pull,he,
      ite_eq_left rfl,one_mul]
    exact exterior T u n h (D₁) rfl a hf (F.measurable_core' d)
      measurable_id 1 (Time.measurable_templateCost F d)
      (fun _ _ hy => Time.template_radius d hy) (some d) Frame.unit i rfl
      (fun _ => rfl) (fun _ _ => Iff.rfl)
  · intro b _ hb
    erw [Touch.Halo.slot_scale,he,ite_eq_right (Ne.symm hb),zero_mul]
  · exact fun hx => (hx (Finset.mem_univ d)).elim

theorem bare_slot (d : Fin 1) (i : Fin r) :
    Touch.Halo.slot (Exterior.bare h s) T u n (d,i) = trace T u n (D₁) N none i := by
  unfold Exterior.bare
  erw [Touch.Halo.slot_finite,Touch.Halo.slot_pull]
  exact exterior T u n h (D₁) rfl a hf Frame.measurable_shellsOnly measurable_snd 0
    (Time.measurable_extent F) (fun _ _ hy => Time.ring_radius hy) none
    (Flow.vacant,Frame.unit) i rfl (fun _ => rfl) (fun _ _ => Iff.rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
