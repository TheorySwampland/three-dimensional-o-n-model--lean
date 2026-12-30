module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Wick

/-! Each clipped plane observation can choose its rectangle and
its own sequence of finite digits. The same approximations remain
valid after an arbitrary moving lattice displacement. -/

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
open Probe (Fits box_bound box_continuous measurable_value value_bound)
open Light.Plane (rectangle)
open Lift (Steps Cut)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {S : LatticeFamily} {b : ℕ → Band}
    {a z : ℕ → Spacing} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} {t : ℕ → ℝ}
    (T : Probe.Traces hm) {f : Cut → ℕ → Reading}

def normalized (k : Cut) : Field 2 → ℝ :=
  Probe.box k.c ∘ T.read k.letter.color k.letter.level k.letter.point.2

theorem normalized_bound (k : Cut) (w : Field 2) : |normalized T k w| ≤ 1 :=
  box_bound k.pos _

theorem normalized_measurable (k : Cut) : Measurable (normalized T k) :=
  (box_continuous _).measurable.comp ((T.measurable _ _ _).mono zeroRecord_le le_rfl)

theorem normalized_mul (k : Cut) (w : Field 2) :
    k.c * normalized T k w = (T.observation k.letter k.pos).value w := by
  unfold normalized
  rw [Function.comp_apply,Probe.box,mul_div_cancel₀ _ k.pos.ne']
  rfl

structure Matched (ρ : Measure Ξ) (π : ℕ → Ξ → Config) (G : Ξ → Field 2)
    (t : ℕ → ℝ) (T : Probe.Traces hm) (f : Cut → ℕ → Reading) : Prop where
  fits : ∀ (k : Cut) n, Fits t (rectangle k.d k.e) n (f k n)
  limit : ∀ k, Tendsto (fun n => ∫ ξ, ((f k n).value (π n ξ) - normalized T k (G ξ))^2 ∂ρ)
    atTop (𝓝 0)

def Available (ρ : Measure Ξ) (π : ℕ → Ξ → Config) (G : Ξ → Field 2)
    (t : ℕ → ℝ) (T : Probe.Traces hm) : Prop :=
  ∀ k : Cut, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
    ∃ u : Reading, Fits t (rectangle k.d k.e) n u ∧
      (∫ ξ, (u.value (π n ξ) - normalized T k (G ξ))^2 ∂ρ) ≤ ε

omit [IsProbabilityMeasure ρ] in
theorem choose_readings (hfit : Available ρ π G t T) :
    ∃ f, Matched ρ π G t T f := by
  choose f hf hc using fun k => Probe.choose_digits
    (fun n u => ∫ ξ, (u.value (π n ξ) - normalized T k (G ξ))^2 ∂ρ)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (hfit k)
  exact ⟨f,hf,hc⟩

include r hS h in
theorem matched_shift (hf : Matched ρ π G t T f)
    {u : ℕ → Site} {v : Point 2} (hu : Tendsto (fun n => location (a n) (u n)) atTop (𝓝 v))
    (k : Cut) :
    BoundedSquare ρ (fun n ξ => (f k n).value (shift (u n) (π n ξ)))
      (fun ξ => normalized T k (move v (G ξ))) := by
  have hz (n) : MemLp (f k n).value 2 (XY.freeState (b n)).toMeasure :=
    MemLp.of_bound (measurable_value _).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (value_bound _ σ))
  have hx : MemLp (normalized T k) 2 Q.toMeasure :=
    MemLp.of_bound (normalized_measurable T k).aestronglyMeasurable 1
      (.of_forall fun w => (Real.norm_eq_abs _).trans_le (normalized_bound T k w))
  exact ⟨translate_square r hS h hu hz hx
    ⟨hx.comp_measurePreserving r.field,fun n => (hz n).comp_measurePreserving (r.mesh n),hf.limit k⟩,
    1,zero_le_one,fun _ _ => value_bound _ _,fun _ => normalized_bound T k _⟩

include r hS h in
theorem shifted_matches (hf : Matched ρ π G t T f)
    {u : ℕ → Site} {v : Point 2} (hu : Tendsto (fun n => location (a n) (u n)) atTop (𝓝 v)) :
    Matched ρ (fun n => shift (u n) ∘ π n) (move v ∘ G) t T f :=
  ⟨hf.fits,fun k => (matched_shift r hS h T hf hu k).square.limit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
