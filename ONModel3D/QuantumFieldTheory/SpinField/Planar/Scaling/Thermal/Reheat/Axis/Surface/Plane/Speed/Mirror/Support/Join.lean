module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Support.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Support.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Join
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Join

/-! A separated pair of gates inserts the product of their readings.
Each reading has the prescribed spatial and temporal support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Support

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open StatisticalMechanics.PhaseDiagram.Pressure
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row area area_plane hit flip_eq)
open Surface.Bridge (sideFactor)

variable (β : Band)

open Recovery.Plane.Sheet.Mirror (Gate reflection half)
open Recovery.Plane.Sheet.Mirror.Support (hit_join joinGate hit_indicator time_le_one)
open UniqueCFT.Entropy (split cylinder_split_symm)

variable {s t : Finset Bit} {x y : Row s} {a b : Row t}

theorem value_joinGate (hs : Disjoint (neighborhood (area s)) (area t))
    (B : Gate x y) (C : Gate a b) (σ : Config) :
    Block.value β (joinGate hs B C) σ = Block.value β B σ * Block.value β C σ := by
  have hf : Block.factor β (joinGate hs B C) (reflection 0 0 σ) =
      Block.factor β B (reflection 0 0 σ) * Block.factor β C (reflection 0 0 σ) :=
    side_factor_union β s t B.rot C.rot hs (reflection 0 0 σ)
  rw [Block.value,Block.value,Block.value,hit_join]
  by_cases hx : σ ∈ hit x <;> by_cases ha : σ ∈ hit a
  · rw [Set.indicator_of_mem (show σ ∈ hit x ∩ hit a from ⟨hx,ha⟩),
      Set.indicator_of_mem hx,Set.indicator_of_mem ha,hf,Complex.ofReal_mul]
  · rw [Set.indicator_of_notMem (show σ ∉ hit x ∩ hit a from fun he => ha he.2),
      Set.indicator_of_notMem ha,mul_zero]
  · rw [Set.indicator_of_notMem (show σ ∉ hit x ∩ hit a from fun he => hx he.1),
      Set.indicator_of_notMem hx,zero_mul]
  · rw [Set.indicator_of_notMem (show σ ∉ hit x ∩ hit a from fun he => hx he.1),
      Set.indicator_of_notMem hx,zero_mul]

private theorem value_measurable_of_depends (B : Gate x y) {U : Set Site}
    (hf : DependsOn (fun σ => sideFactor β s B.rot (reflection 0 0 σ)) U)
    (hx : DependsOn ((hit x).indicator (fun _ => (1:ℝ))) U) :
    Measurable[observed 2 U] (Block.value β B) := by
  refine measurable_observed ((Block.value_measurable β B).mono (observed_le 2 _) le_rfl) ?_
  intro σ τ h
  have he (ξ : Config) : Block.value β B ξ = Complex.ofReal ((hit x).indicator (fun _ => (1:ℝ)) ξ) *
      (Block.factor β B (reflection 0 0 ξ) : ℂ) := by
    by_cases hi : ξ ∈ hit x <;> simp [Block.value,hi]
  have hfactor : Block.factor β B (reflection 0 0 σ) = Block.factor β B (reflection 0 0 τ) := hf h
  rw [he,he,hx h,hfactor]

theorem value_time (B : Gate x y) :
    Measurable[observed 2 (upper 0 0 ∩ lower 0 1)] (Block.value β B) := by
  apply value_measurable_of_depends β B
  · have hsub : ((neighborhood (area s) : Set Site) ∩ upper 0 0) ⊆ upper 0 0 ∩ lower 0 1 :=
      fun _ hu => ⟨hu.2,(abs_le.mp (time_le_one hu.1)).2⟩
    exact (reflected_factor β s B.rot).mono hsub
  · refine (hit_indicator s x).mono fun u hu => ?_
    have h : u 0 = 0 := area_plane s hu
    exact ⟨h.ge,h.le.trans (by decide)⟩

theorem value_side (B : Gate x y) (side : Bool) (j : Fin 3) (m : ℤ)
    (h : ∀ u ∈ area s, if side then m+1 ≤ u j else u j ≤ m-1) :
    Measurable[observed 2 (half side j m)] (Block.value β B) := by
  cases side
  · have hr := read_lower β s B.rot x j m h
    exact value_measurable_of_depends β B hr.2.1 hr.2.2
  · have hr := read_upper β s B.rot x j m h
    exact value_measurable_of_depends β B hr.2.1 hr.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Support
end
