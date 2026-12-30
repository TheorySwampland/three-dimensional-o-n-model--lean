module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Costs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Bounded
import Mathlib.Tactic.Positivity

/-! A single family of rectangle bounds gives both strip comparisons
and a common orientation for all physical exterior tests.
The lattice comparisons yield all disk and ray laws on the very
same physical model used for the clipped-spin readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter Real MeasureTheory UniqueCFT.Entropy.Sweep
open Equator.Window.Pulse

structure Panels (C d : ℝ) : Prop where
  nonneg : 0 ≤ C
  positive : 0 < d
  bound : ∀ β : Length.Band, ∀ᵐ ω ∂UniqueCFT.Entropy.Sweep.law, Tube.Box.Bound Equator.Plane.layer (record β) ω C d

variable {C d : ℝ} (a : Panels C d) (b : ℕ → Length.Band)

include a

theorem Panels.strips : Rectangle.Strips b C d :=
  ⟨a.nonneg,a.positive,
    fun i => (partition (b i)).buffered a.nonneg a.positive (a.bound _),
    fun i => (partition (b i)).separated a.positive (a.bound _),
    fun i => (partition (b i)).partition (entropy_translation _) a.nonneg (a.bound _)⟩

theorem Panels.rectangles {t : ℕ → ℝ} {U : Ultrafilter ℕ} (ht : Tendsto t U atTop) :
    Room.Rectangles b t U := by
  obtain ⟨ω,hω,hb⟩ := (ae_mem_cell.and (ae_all_iff.mpr fun i => a.bound (b i))).exists
  refine ⟨C,a.nonneg,ω,hω,?_⟩
  intro x y W D r hW hD hr
  filter_upwards [(tendsto_exp_atTop.comp ht).eventually_ge_atTop (d/r)] with i hi
  exact hb i _ _ _ _ _ (by positivity) (by positivity)
    ((mul_pos (exp_pos _) hW).trans_le (le_max_left _ _)) (by positivity) ((div_le_iff₀ hr).mp hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter MeasureTheory
open Equator.Loop.Time
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {b : ℕ → Length.Band} {G : Ground H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot] {C d : ℝ}

theorem Source.spacetime_of_calm (q : Source G) (a : Panels C d)
    (hc : Contact.Calm b t) (hprice : Price b t U)
    (hU : (U : Filter ℕ) ≤ atTop) (ht : Tendsto t U atTop) (hv : V ≤ Light.mesh U)
    (hp : Pairs b G.vacuum (planeNet G.net) t V)
    (he : Enlargement b G.vacuum (planeNet G.net) t V) :
    Nonempty (Spacetime G) :=
  Contact.spacetime q hc (a.strips b) hprice hU ht hv hp he
    (Contact.bounded_contact hprice hU hv q.unit q.planar hp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
