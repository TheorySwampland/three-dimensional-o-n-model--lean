module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row

/-! The one-root and two-root readings share a coupling. The inner
index set and all vertex identifications are independent of temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Wired (mode mode_swap mode_one mode_le_one)
open Equator.Window.Ramp.Budget.Trial.Wired.Pair (inner moment root_eq)
open Thermal.Length (Band in_band)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)

open Current.Twist.Row.Jump (four_formula)

def graph (β : Band) (d N : ℕ) :=
  identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot (outside (d+1) N))

def score (β : Band) (l m N : ℕ) :=
  Thermal.Ring.Patch.τ (freeGraph (in_band β.property).1.le (box N)) (outside m N) (left l N)

def mass (β : Band) (s d N : ℕ) := moment (graph β d N) (inner s N) none

variable {s d N : ℕ} {β : Band}

theorem score_le (β : Band) (s d N : ℕ) : score β s d N ≤ 1 := Thermal.Ring.Patch.le_one ..

theorem first_le (β : Band) (μ : Plan.Scale.State) (hs : s ≤ d) (hN : d+1 ≤ N) (o : Site) :
    Relay.harmonic β μ (move o (box d)) (move o (box s)) 1 ≤ score β s (d+1) N := by
  have hd : Disjoint (left s N) (outside (d+1) N) := by
    refine disjoint_left.mpr fun x hx hx' => outside_iff.mp hx' ?_
    exact Critical.Cut.box_subset hs (mem_left.mp hx)
  have hb (x : ↥(box N)) (_ : x.val ∈ box (d+1)) (hx : x.val ∉ box d) :
      x ∈ outside (d+1) N := outside_iff.mpr hx
  refine (embed (in_band β.property).1.le μ o 1 hs hN hb).trans_eq ?_
  rw [mode_swap _ hd,mode_one]
  rfl
private theorem identify_comp {V E I W : Type} (g : NonGaussian.Bridge.Graph V E)
    (f : V → I) (q : I → W) :
    identify (identify g f) q = identify g (q ∘ f) := rfl

theorem mass_eq (hs : s ≤ d) (N : ℕ) :
    mass β s d N = mode (freeGraph (in_band β.property).1.le (box N)) (left s N) (outside (d+1) N) 2 := by
  have he : oneRoot (inner s N) none = some none := by simp [oneRoot,Trial.Wired.Pair.inner]
  simp only [mass,moment,he,four_formula,NonGaussian.Bridge.Graph.weaken_one,
    Pi.one_apply,Real.sqrt_one,one_mul]
  have comp : identify (graph β d N) (oneRoot (inner s N)) =
      identify (freeGraph (in_band β.property).1.le (box N)) (root (left s N) (outside (d+1) N)) := by
    rw [root_eq hs,graph,identify_comp]
  rw [mode,comp,div_pow,sq,sq]
  exact congrArg (fun K => XY.fourier _ K _) (rfl :
    (identify (freeGraph (in_band β.property).1.le (box N)) (root (left s N) (outside (d+1) N))).coupling =
    (freeGraph (in_band β.property).1.le (box N)).coupling)

theorem mass_le_one (hs : s ≤ d) (N : ℕ) : mass β s d N ≤ 1 := by
  rw [mass_eq hs]
  exact mode_le_one ..

theorem mass_nonneg (β : Band) (s d N : ℕ) : 0 ≤ mass β s d N :=
  Thermal.Length.Arrival.four_nonneg ..

theorem second_le (β : Band) (μ : Plan.Scale.State) (hs : s ≤ d) (hN : d+1 ≤ N) (o : Site) :
    Relay.harmonic β μ (move o (box d)) (move o (box s)) 2 ≤ mass β s d N := by
  rw [mass_eq hs]
  exact embed (in_band β.property).1.le μ o _ hs hN (fun _ _ hx => outside_iff.mpr hx)

theorem first_eq (β : Band) (s d N : ℕ) :
    fixed (graph β d N) none (inner s N) = score β s (d+1) N :=
  (Thermal.Ring.Patch.tau_eq_fixed ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
end
