module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Source

/-! A second sheet that changes the price of marks only agrees with
the original sheet on initial graphs, private updates and center legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading

open Network Network.Flow Critical MeasureTheory
open Slot (Room Mass Local point readAt)
open Mark (Book Space)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (Detector)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u γ Δ σ : ℝ} {η : Wide}
    {o o₀ : F.Tables} {i : Fin 2} {ψ : RealTest} {L L₀ : Table.Map (Local F u)}
    {Q : FieldLaw 2} {J : Space ℝ →ₗ[ℝ] ℝ} {h : Room F u η γ}

def Unmarked (η : Wide) (o o₀ : F.Tables) : Prop :=
  ∀ w, Plain w → Network.Flow.value F.cost F.period_pos o η.width w =
    Network.Flow.value F.cost F.period_pos o₀ η.width w

theorem compare_probe (hu : Unmarked η o o₀)
    (hp : Probe h.fit.one h.upper η i o (F.slice o η.width) ψ L)
    (hp₀ : Probe h.fit.one h.upper η i o₀ (F.slice o₀ η.width) ψ L₀)
    {W : Mass F u} (hw : Ordinary η W) : N.eval _ W L = N.eval _ W L₀ := by
  rw [← sub_eq_zero,← map_sub]
  refine hw _ (fun w hplain => ?_)
  rw [map_sub,sub_eq_zero,hp,hp₀]
  refine integral_congr_ae (.of_forall fun y => congrArg (ψ y * ·) ?_)
  change Slot.pairing h.fit.one h.upper η (single i y) o (F.slice o η.width) (point η w) =
    Slot.pairing h.fit.one h.upper η (single i y) o₀ (F.slice o₀ η.width) (point η w)
  rw [Slot.pairing_point,Slot.pairing_point,F.put_slice,F.put_slice]
  exact hu _ (Plain.join (fun _ => rfl) hplain)

variable [Fintype κ] {b : Book κ} {D : Module.End ℝ (κ → ℝ)}
    (s : System Q Δ) (ha : Mark.Agrees J (normalizedKernel Q) Δ)
    (ht : b.Printed J D F (Network.Flow.value F.cost F.period_pos o₀ η.width))
    (hu : Unmarked η o o₀) (p : Slot.Placement F u)
    {R : Report.Replacement F u Δ σ}
    (hl : ∀ j, R.leg j R.base = F.ends.unit.val^(-Δ) • point η (h.centerLeg p j))

include s ha ht hu hl

theorem center (i j : Fin 2) {y : Point 2} (hy : 1 + F.protect < ‖y‖) :
    N.eval _ (R.leg j R.base) (readAt h.fit.one h.upper η (single i y) o (F.slice o η.width)) =
      normalizedKernel Q 2 ![i,j] ![y,0] := by
  let w := h.centerLeg p j
  have hO := single_remote F i hy
  have hw := hO.join h.fit h.upper w.property
  have hp : Plain (join (single i y) w.val) := Plain.join (fun _ => rfl) (fun _ => rfl)
  have hx : y ≠ 0 := norm_pos_iff.mp ((add_pos one_pos h.fit.pos).trans hy)
  rw [hl,map_smul,_root_.smul_apply,smul_eq_mul]
  change _ * Slot.pairing h.fit.one h.upper η (single i y) o (F.slice o η.width) (point η w) = _
  rw [Slot.pairing_point,F.put_slice,hu _ hp,b.state_eq J D ht hw
    (Slot.tuned_join F hO.tuned w.property.2.1),b.plain J D h.fit hw hp]
  exact center_pair s ha hx i j _

theorem normalized_leg (a : Detector (1+F.protect))
    (hp : Probe h.fit.one h.upper η i o (F.slice o η.width) (a.probe Δ) L) :
    N.eval _ (R.leg i R.base) L = 1 := by
  rw [hp]
  refine Eq.trans ?_ ((a.normalized_pair s i i).trans (ite_eq_left rfl))
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport ⇑(a.probe Δ)
  · exact congrArg ((a.probe Δ) y * ·) (center s ha ht hu p hl i i (a.probe_far hy))
  simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading
end
