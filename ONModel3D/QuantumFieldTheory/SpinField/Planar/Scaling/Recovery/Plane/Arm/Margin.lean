module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Lift
import Mathlib.Tactic.Positivity

/-! The vacuum compression of an arbitrary sequence of finite diagonal
readings belongs to the magnetic Hilbert space. The support may escape
every bounded physical window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Scaling.Equator.Loop.Time
open Hole (Reading)
open scoped Topology

open Strong
open Light.Plane (nested nested_le)
open Light.Recover (pullback pullback_inner)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "V" => nested U W
local notation "hv" => nested_le U hW
local notation "P" => Light.Plane.realize hν hv (ht.mono_left hu)
local notation "Ω" => Light.Plane.origin hν hv (ht.mono_left hu)
local notation "j" => Embedding.j r hν hS ha hl hn hu hv ht he

set_option maxHeartbeats 850000 in
theorem magnetic (b : ℕ → Reading) :
    pullback P (Magnetic.op V b) Ω ∈ Set.range j := by
  let D := Metric.ball (0 : ℂ) 1
  have hcy := Physical.cyclic hν hS ha hl hn hu hW ht he D Metric.isOpen_ball
    ⟨0,Metric.mem_ball_self one_pos⟩
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  choose E c hE hfit htest using fun n => entry hν hu hv ht he b (hδ n)
  let ξ (n : ℕ) := pullback P (Magnetic.op V (c n)) Ω
  have hb (n : ℕ) : ‖ξ n‖ ≤ 1 := by
    refine ((pullback P (Magnetic.op V (c n))).le_opNorm Ω).trans ?_
    rw [Light.Plane.origin_norm,mul_one]
    exact Diagonal.norm_le hν hW (ht.mono_left hu) (c n)
  have hm (n : ℕ) : ξ n ∈ Set.range j :=
    bounded r hν hS ha hl hn hu hW ht he (c n) fun _ hs =>
      Heat.of_readings r hν hS ha hl hn hu ht he hW (c n) (hE n) (hfit n) hs
  refine range_of_cyclic j hcy ξ hb hm ?_
  intro A hA
  obtain ⟨X,hX,hact⟩ := Lower.Far.localized_vector hv
    (Rows.patch_fit hv (sites t alignedPose D)) (localized hν hW (ht.mono_left hu)) hA Ω
  obtain ⟨C,hC⟩ := X.property
  rw [Light.Plane.realize_origin] at hact
  have herr (n : ℕ) :
      ‖inner ℂ (A Ω) (ξ n) - inner ℂ (A Ω) (pullback P (Magnetic.op V b) Ω)‖ ≤
        (4*C + 2*C^2 + 1)*δ n := by
    dsimp only [ξ]
    rw [norm_sub_rev,pullback_inner,pullback_inner,Light.Plane.realize_origin,← hact,
      Magnetic.op,Magnetic.op,Reading.multiplier_state,Reading.multiplier_state]
    exact htest n X hX C hC
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) herr
  simpa only [mul_zero] using hδ₀.const_mul (4*C + 2*C^2 + 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
end
