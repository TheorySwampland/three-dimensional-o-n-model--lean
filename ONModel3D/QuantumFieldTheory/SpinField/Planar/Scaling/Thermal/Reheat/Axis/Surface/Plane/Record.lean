module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Heat

/-! The actual row clock converges at every time in a fixed finite
word. The same argument allows a moving nonnegative initial time. -/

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

open Selection.Letter.Packet.Field.Plane (zeroRecord_le)
open Recovery.Plane.Hole (Reading)
open Recovery.Strong
open Recovery (location)
open Equator.Rigid.Special.Axis
open Probe (Fits box box_bound box_continuous measurable_value value_bound)
open Light.Plane (rectangle)
open Lift (Steps Cut)

open Recovery.Plane.Embedding (duration time_position)
open Selection.Letter.Packet.Field.Annulus (measurable_move)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {S : LatticeFamily} {b : ℕ → Band}
    {a z : ℕ → Spacing} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Probe.Traces hm) {f : Cut → ℕ → Reading} (hf : Matched ρ π G t T f)

theorem measurable_observe (l : Steps) (s : ℝ) : Measurable (Lift.observe T l s) := by
  induction l generalizing s with
  | nil => exact measurable_const
  | cons z l ih =>
    obtain ⟨u,k⟩ := z
    have hm : Measurable (T.observation k.letter k.pos).value := by
      rw [show (T.observation k.letter k.pos).value = fun w => k.c * normalized T k w from
        funext fun w => (normalized_mul T k w).symm]
      exact measurable_const.mul (normalized_measurable T k)
    exact (hm.comp (measurable_move _)).mul (ih _)

include r hS h ht he hf

theorem record_at (l : Steps) (hl : ∀ z ∈ l, 0 < z.1)
    {m : ℕ → ℕ} {q : ℝ} (h₀ : Tendsto (fun n => (a n).val * (m n : ℝ)) atTop (𝓝 q)) :
    BoundedSquare ρ (fun n => record t f n l (m n) ∘ π n) (Lift.observe T l q ∘ G) := by
  induction l generalizing m q with
  | nil => exact BoundedSquare.const 1
  | cons z l ih =>
    obtain ⟨s,k⟩ := z
    have hs : 0 < s := hl (s,k) List.mem_cons_self
    let d (n) := m n + delay t n s
    have hd : Tendsto (fun n => (a n).val * (d n : ℝ)) atTop (𝓝 (q+s)) := by
      simpa only [d,delay,Nat.cast_add,mul_add] using h₀.add (duration ht he hs)
    have hx := matched_shift r hS h T hf (time_position hd) k
    have hy := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hd
    have hz := ((BoundedSquare.const k.c).mul hx).mul hy
    simpa only [Function.comp_def,record,Lift.observe,normalized_mul,d] using hz

theorem record_limit (l : Steps) (hl : ∀ z ∈ l, 0 < z.1) :
    BoundedSquare ρ (fun n => record t f n l 0 ∘ π n) (Lift.observe T l 0 ∘ G) :=
  record_at r hS h ht he T hf l hl (m := fun _ => 0) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
