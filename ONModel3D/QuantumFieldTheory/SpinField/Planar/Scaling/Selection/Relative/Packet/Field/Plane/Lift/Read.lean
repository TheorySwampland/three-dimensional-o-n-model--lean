module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Lift.Limit

/-! The limiting contraction is defined on ambient letter L².
Its exact values on boxes determine every finite table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Filter MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

def lift : Hilbert v.q →L[ℝ] Radial.Ambient Q := (Lift.exists_lift v).choose

theorem lift_limit (F : Hilbert v.q) :
    Tendsto (fun n => Lift.stage v n F) atTop (𝓝 (lift v F)) :=
  (Lift.exists_lift v).choose_spec F

theorem lift_norm (F : Hilbert v.q) : ‖lift v F‖ ≤ ‖F‖ :=
  le_of_tendsto (lift_limit v F).norm (.of_forall fun n => Lift.stage_norm v n F)

theorem lift_expand (n : ℕ) (f : (↥(box n) → A) → ℝ) :
    lift v ((Hilbert.tests v.q).expand (box n) f) =ᵐ[(normalizedLaw Q).toMeasure] mean v.W n f := by
  have he : lift v ((Hilbert.tests v.q).expand (box n) f) = Lift.table v n f := by
    refine tendsto_nhds_unique (lift_limit v _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with j hj
    exact (Lift.stage_expand v (cubes.increase (Nat.succ_le_succ hj)) f).symm
  rw [he]
  exact (v.cylinder f).represents v.system

theorem lift_eq (T : Finset Site) (f : (↥T → A) → ℝ) :
    lift v ((Hilbert.tests v.q).expand T f) =ᵐ[(normalizedLaw Q).toMeasure] Low.value v.W T f := by
  obtain ⟨n,ht⟩ := (StatisticalMechanics.eventually_subset_box T).exists
  rw [Tests.expand_refine _ ht]
  refine (lift_expand v n _).trans (.of_forall fun ω => ?_)
  have he (S : Finset Site) (x : ↥S → A) :
      (v.W.sensor.given ω).real (event S x) = probability v.W S x ω := by
    rw [measureReal_def,event,Reference.Sensor.given_cylinder,ENNReal.toReal_ofReal]
    · rfl
    exact Finset.prod_nonneg fun i _ => ((v.W.sensor.read ω i.val).positive (x i)).le
  rw [mean,Low.value]
  simp_rw [← he]
  have hh : Set.MapsTo (project (A := A) ht) (Finset.univ : Finset (↥(box n) → A))
      (Finset.univ : Finset (↥T → A)) := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hh
    (fun x => (f ∘ project ht) x * (v.W.sensor.given ω).real (event (box n) x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← fiber _ ht x,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by
    rw [Function.comp_apply,(Finset.mem_filter.mp hy).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
