module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin
import Mathlib.Tactic.Positivity

/-! Positive-time approximation places bounded readings in the
magnetic range. A uniform exterior estimate and cyclicity extend
the conclusion to arbitrary moving finite tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin

open Critical Filter MeasureTheory
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Length (Band)
open Planar.Recovery.Plane (space vacuum)
open Planar.Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]

open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Planar.Recovery.Plane.Embedding (realVector)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong
open StatisticalMechanics.PhaseDiagram
open Planar.Recovery.Plane

open Set
open Equator.Contact.Outer (sites)
open Light.Recover (pullback)
open Light.Plane (nested nested_le)
open Magnetic (op op_self)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Arm.Diagonal (net generators mem_net)


variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => realize β v₀ τ
local notation "N" => localNet β v₀ τ
local notation "H" => Hilbert β v₀ τ
local notation "Ω" => origin β v₀ τ

variable {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)
    (hg₀ : Generation t (realize β (nested_le U hW) (ht.mono_left hu))) (hi : Opening.Expands r)

local notation "D₀" => net P N J

open Light.Recover (pullback_inner)
open Planar.Recovery.Plane.Arm.Margin (range_of_cyclic)

include r hS hβ he l

theorem bounded (b : ℕ → Reading) {D : Set ℂ} (hD : Bornology.IsBounded D)
    (hfit : ∀ᶠ i in U, ∀ j ∈ (b i).s, planePosition (a i) j.1 ∈ D) :
    pullback P (Magnetic.op V b) Ω ∈ Set.range J := by
  let η := Magnetic.op V b (Light.Ultra.vector V (state β))
  obtain ⟨y,hy⟩ := Footprint.Exterior.Heat.project_mem (clock β t) V
    ((inject β v₀ τ).comp J) η
    (fun s hs => Heat.of_readings r hS hβ hu hW ht l he b hD hfit hs)
  change inject β v₀ τ (J y) = ((clock β t).regular V).orthogonalProjectionOnto η at hy
  refine ⟨y,?_⟩
  apply ext_inner_left ℂ
  intro x
  rw [pullback_inner,realize_origin,← (inject β v₀ τ).inner_map_map,hy,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

set_option maxHeartbeats 1000000 in
theorem magnetic (b : ℕ → Reading) :
    pullback P (Magnetic.op V b) Ω ∈ Set.range J := by
  let D := Metric.ball (0 : ℂ) 1
  have hcy := l.ambient.cyclic D Metric.isOpen_ball
    ⟨0,Metric.mem_ball_self one_pos⟩
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  choose E c hE hfit htest using fun n => entry β hu v₀ ht he hβ.mass b (hδ n)
  let ξ (n : ℕ) := pullback P (Magnetic.op V (c n)) Ω
  have hb (n : ℕ) : ‖ξ n‖ ≤ 1 := by
    refine ((pullback P (Magnetic.op V (c n))).le_opNorm Ω).trans ?_
    rw [origin_norm,mul_one]
    exact Diagonal.norm_le (β := β) hu hW ht (c n)
  have hm (n : ℕ) : ξ n ∈ Set.range J :=
    bounded r hS hβ hu hW ht he l (c n) (hE n) (hfit n)
  refine range_of_cyclic J hcy ξ hb hm ?_
  intro A hA
  have hd : Sweep.Window D := ⟨Metric.isOpen_ball.measurableSet,Metric.isBounded_ball⟩
  obtain ⟨X,hX,hact⟩ := Lower.Far.localized_vector v₀
    (Rows.patch_fit v₀ (sites t alignedPose D)) (l.localized Metric.isOpen_ball hd
      (Rows.patch_fit v₀ _) (.of_forall fun _ => Finset.Subset.refl _)) hA Ω
  obtain ⟨C,hC⟩ := X.property
  rw [realize_origin] at hact
  have herr (n : ℕ) :
      ‖inner ℂ (A Ω) (ξ n) - inner ℂ (A Ω) (pullback P (Magnetic.op V b) Ω)‖ ≤
        (4*C + 2*C^2 + 1)*δ n := by
    dsimp only [ξ]
    rw [norm_sub_rev,pullback_inner,pullback_inner,realize_origin,← hact,
      Magnetic.op,Magnetic.op,multiplier_state,multiplier_state]
    exact htest n X hX C hC
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) herr
  simpa only [mul_zero] using hδ₀.const_mul (4*C + 2*C^2 + 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin
end
