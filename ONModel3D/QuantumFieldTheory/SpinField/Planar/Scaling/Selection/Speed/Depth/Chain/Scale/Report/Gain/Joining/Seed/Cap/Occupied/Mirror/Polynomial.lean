module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! Represent the full product of magnetic polynomials in a retained layout on the common compact record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference
open Reference.Reflection (FinitePositive)
open Recovery.Layer.Match
open Equator.Rigid (normalizedLaw)
open Selection.Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Recovery.Letter.Restart (wide)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {m N R K : ℕ} {v i : Site}
    {f g : (Probe → ℝ) → ℝ}

open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior.Ball (Compact)
local notation "Win" => Recovery.Strong.Magnetic.Window
open Network Network.Flow
open Letter.Period.Magnetic.Initial (Polynomial Moments)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Placement (Layout)
open Stress.Multiple.Expansion.Window (placeTest placeTest_support placeTest_compact)
open Stress.Geometry.Probe (component_support component_compact)
variable {κ : Type} {F : Frame κ} {n : ℕ} {u q b B : ℝ}
    {L : Layout F u b n} (hL : Occupied.Exterior.Inside (exterior m R v N) B L)
    (hq : q ≤ u) (p : Fin n → Letter.Period.Magnetic.Initial.Polynomial q)

def component (Δ : ℝ) (hL : Occupied.Exterior.Inside (exterior m R v N) B L)
    (hq : q ≤ u) (p : Fin n → Letter.Period.Magnetic.Initial.Polynomial q) (i : Fin n) (j : Fin (p i).n) :
    Win (exterior m R v N) := by
  let c := (p i).color j
  let t := (p i).test c
  have ht : HasCompactSupport ⇑t :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) ((p i).support c)
  refine ⟨componentTest (N := 2) c (placeTest Δ (L.scale i) (L.center i) t),
    component_compact c (placeTest_compact _ _ _ ht),?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := placeTest_support Δ (L.scale i) (L.center i) ht (component_support c _ hx)
  apply hL.points i
  rw [add_sub_cancel_right,norm_smul_of_nonneg (L.scale i).property.le]
  exact mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp
    ((p i).support c hy)).trans hq) (L.scale i).property.le

def polynomial (Δ : ℝ) (hL : Occupied.Exterior.Inside (exterior m R v N) B L)
    (hq : q ≤ u) (p : Fin n → Letter.Period.Magnetic.Initial.Polynomial q) (s : Probe → ℝ) :=
  ∏ i, ∏ j, value Δ (component Δ hL hq p i j) s

theorem measurable_polynomial (Δ : ℝ) : Measurable (polynomial Δ hL hq p) :=
  Finset.measurable_prod _ fun _ _ => Finset.measurable_prod _ fun _ _ => measurable_value ..

variable {μ : FieldLaw 2} {w : Fin n → Field 2 → Field 2}
    (hw : ∀ i, View μ Δ (L.scale i) (L.center i) (w i))

include hw in
theorem polynomial_record (ω : Field 2) :
    polynomial Δ hL hq p (record Δ m R v N ω) = ∏ i, (p i).value (w i ω) := by
  unfold polynomial
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [value_record]
  exact ((hw i).places _ _ _).symm

include hw in
theorem polynomial_moments (hm : FirstZero.RegularLaw μ) :
    Letter.Period.Magnetic.Initial.Moments μ (polynomial Δ hL hq p ∘ record Δ m R v N) := by
  have he : polynomial Δ hL hq p ∘ record Δ m R v N =
      fun ω => ∏ i, (p i).value (w i ω) := funext (polynomial_record hL hq p hw)
  rw [he]
  exact Letter.Period.Magnetic.Initial.Moments.prod _ (X := fun i ω => (p i).value (w i ω))
    (fun i => ((p i).moments hm).view (hw i).preserves)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
