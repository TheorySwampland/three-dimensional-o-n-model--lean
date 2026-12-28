module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Absorb

/-! # Second harmonic on a graph with an identified exterior

The ambient volume is kept in the definition. The two roots are
introduced in the order used in the one-arm replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Current.Twist.Row.Jump (four_formula)

def graph (d N : ℕ) :=
  identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside (d+1) N))

def inner (s N : ℕ) : Finset (Option ↥(box N)) := (left s N).image some

def moment {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (S : Finset V) (x : V) : ℝ :=
  four (identify g (oneRoot S)) none none (oneRoot S x) (oneRoot S x) 1

def mass (s d N : ℕ) : ℝ := moment (graph d N) (inner s N) none

variable {s d N : ℕ}

theorem root_eq (h : s ≤ d) :
    root (left s N) (outside (d+1) N) =
      oneRoot (inner s N) ∘ oneRoot (outside (d+1) N) := by
  funext x
  by_cases hx : x ∈ left s N
  · have he : x ∉ outside (d+1) N :=
      fun h' => outside_iff.mp h' (Critical.Cut.box_subset h (mem_left.mp hx))
    simp [root,oneRoot,inner,hx,he,mem_left.mp hx]
  by_cases hy : x ∈ outside (d+1) N <;>
    simp [root,oneRoot,inner,hx,hy,mem_left.not.mp hx]

private theorem identify_comp {V E I W : Type} (g : NonGaussian.Bridge.Graph V E)
    (f : V → I) (q : I → W) :
    identify (identify g f) q = identify g (q ∘ f) := rfl

theorem mass_eq (hs : s ≤ d) (N : ℕ) :
    mass s d N = mode (freeGraph betaChi_pos.le (box N)) (left s N) (outside (d+1) N) 2 := by
  have he : oneRoot (inner s N) none = some none := by simp [oneRoot,inner]
  simp only [mass,moment,he,four_formula,NonGaussian.Bridge.Graph.weaken_one,
    Pi.one_apply,Real.sqrt_one,one_mul]
  have comp : identify (graph d N) (oneRoot (inner s N)) =
      identify (freeGraph betaChi_pos.le (box N)) (root (left s N) (outside (d+1) N)) := by
    rw [root_eq hs,graph,identify_comp]
  rw [mode,comp,div_pow,sq,sq]
  exact congrArg (fun K => XY.fourier _ K _) (rfl :
    (identify (freeGraph betaChi_pos.le (box N)) (root (left s N) (outside (d+1) N))).coupling =
    (freeGraph betaChi_pos.le (box N)).coupling)

theorem upper (hs : s ≤ d) (N : ℕ) : mass s d N ≤ 1 := by
  rw [mass_eq hs]
  exact mode_le_one ..

theorem nonneg (s d N : ℕ) : 0 ≤ mass s d N :=
  Thermal.Length.Arrival.four_nonneg ..

theorem tau_le (hs : s ≤ d) (hN : d+1 ≤ N) (o : Site) :
    Relay.tau (move o (box s)) (move o (box d)) 2 ≤ mass s d N := by
  rw [mass_eq hs]
  exact embed o _ hs hN (fun _ _ hx => outside_iff.mpr hx)

theorem first_eq (s d N : ℕ) :
    fixed (graph d N) none (inner s N) =
      Thermal.Exclusion.Wall.Response.Vector.score s (d+1) N :=
  (Thermal.Ring.Patch.tau_eq_fixed ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
