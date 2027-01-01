module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Reads
import Mathlib.Tactic.Linarith

/-! Separate the endpoint and marked prices. The low replacement and exterior bound belong to the same reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (Guard response project views CylinderBound bounded_project)
variable {m : Mesh ν S p Q 1} {Y : Field 2 → ℝ} {μ : FieldLaw 2}
    {T : Table} {v : Field 2 → ℝ} {U : Set (Point 2)} {M N : ℝ}

open Acceleration.Support (Fiber)
open Mobius.Table (diagram Sound)
variable {u r : ℝ} {V : Finset Site} {Φ : Flow.Frame κ} {w : Fiber Φ u r V}


open Zoom (signedMass bareCost Watches Signed raw)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Frontier.Letter.Pairing (complexity)
open UniqueCFT.Report (Law)
variable {α c : ℝ} {I : Finset Site} {Z : Type} [Fintype Z]
    {P : Reference.Sensor (Field 2) Z} {f : (↥I → Z) → ℝ}

structure Rate (Φ : Flow.Frame κ) (α c D H q : ℝ) : Prop where
  positive : 0 < α
  exponent : 0 ≤ c
  leg : D ≤ Real.exp c
  wall : α * H ≤ Real.exp c
  scale : 0 ≤ q
  entry : 0 ≤ D
  paid : D ≤ Φ.cost
  marked : α * q ≤ Flow.markPrice Φ.ratio.val
  coarse : 0 ≤ H

omit [Fintype κ] in
theorem Rate.low (h : Rate Φ α c D H q) (w : Flow.Family) :
    α ^ Flow.count w.2 * (D ^ w.1 * H ^ Flow.count w.2) ≤ Real.exp (c * complexity w) := by
  rw [mul_left_comm,← mul_pow]
  have hp := mul_nonneg h.positive.le h.coarse
  refine (mul_le_mul (pow_le_pow_left₀ h.entry h.leg w.1)
    (pow_le_pow_left₀ hp h.wall (Flow.count w.2)) (pow_nonneg hp _)
    (pow_nonneg (Real.exp_pos _).le _)).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp,complexity]
  linarith only [h.exponent]

omit [Fintype κ] in
theorem Rate.high (h : Rate Φ α c D H q) (w : Flow.Family) :
    α ^ Flow.count w.2 * (D ^ w.1 * q ^ Flow.count w.2) ≤ bareCost Φ w := by
  rw [bareCost,mul_left_comm,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ h.entry h.paid _)
    (pow_le_pow_left₀ (mul_nonneg h.positive.le h.scale) h.marked _)
    (pow_nonneg (mul_nonneg h.positive.le h.scale) _) (pow_nonneg Φ.cost_pos.le _)

theorem Reads.low (h : Reads hν m Δ k B D H q O P α w.val f) (hh : Rate Φ α c D H q) :
    ∃ v, Measurable v ∧ (∀ ω, |v ω| ≤ Real.exp (c * complexity w.val)) ∧
      ∀ x, f x = signedMass P (normalizedLaw Q) I v x := by
  obtain ⟨v,hv,he⟩ := h
  have hn := pow_nonneg hh.positive.le (Flow.count w.val.2)
  refine ⟨fun ω => α ^ Flow.count w.val.2 * v ω,hv.1.const_mul _,fun ω => ?_,fun x => ?_⟩
  · rw [abs_mul,abs_of_nonneg hn]
    have hu := hv.2.1 ω
    rw [Flow.endpoints_form,Flow.marks_form] at hu
    exact (mul_le_mul_of_nonneg_left hu hn).trans (hh.low w.val)
  rw [he,signedMass,signedMass,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => mul_left_comm _ _ _)

theorem Reads.high (h : Reads hν m Δ k B D H q O P α w.val f)
    (hh : Rate Φ α c D H q) (ho : Watches P I O) :
    ∑ x, |f x| ≤ bareCost Φ w.val := by
  obtain ⟨v,hv,he⟩ := h
  have hn := pow_nonneg hh.positive.le (Flow.count w.val.2)
  simp only [he,abs_mul,abs_of_nonneg hn,← Finset.mul_sum]
  have hu := Zoom.CylinderBound.total P hv.2.2.1 hv.memLp ho
  rw [Flow.endpoints_form,Flow.marks_form] at hu
  exact (mul_le_mul_of_nonneg_left hu hn).trans (hh.high w.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
