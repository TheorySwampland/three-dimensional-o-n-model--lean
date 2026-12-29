module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Estimate
import Mathlib.Tactic.Ring

/-! Filter all deterministic coarse coordinates at the same
distance. The retained part is external to the requested wall,
and each coordinate of a successive difference is one band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast gap_symm gap_triangle gap_le surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

open Equator.Window.Ramp.Budget.Plan.Scale
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Selection.Observation.Estimate
open scoped Classical

variable {I : Type} {l m n : ℕ} {i : Site} {w : I → Site → ℝ}
    {Y : I → Observable} {W z : ℝ}

def stencil (l m : ℕ) (w : I → Site → ℝ) (z : ℝ) (Y : I → Observable)
    (i : Site) (n : ℕ) (σ : SpinConfiguration 2) (a : I) :=
  filtered (box m) (fun j => w a j * (z * cell l (Y a) j σ)) i n

def stepWeight (i : Site) (n : ℕ) (w : Site → ℝ) (j : Site) :=
  (cut n (gap i j) - cut (n+1) (gap i j)) * w j

theorem stencil_zero (σ : SpinConfiguration 2) (a : I) :
    stencil l m w z Y i 0 σ a =
      ∑ j ∈ (box m).erase i, w a j * (z * cell l (Y a) j σ) :=
  filtered_zero ..

theorem stencil_continuous (hy : ∀ a, Continuous (Y a)) :
    Continuous (stencil l m w z Y i n) := by
  exact continuous_pi fun a => continuous_finsetSum _ fun j _ =>
    ((continuous_const.mul (continuous_const.mul (cell_continuous l (hy a) j))) :
      Continuous (fun σ => w a j * (z * cell l (Y a) j σ))).const_smul (cut n (gap i j))

theorem stencil_outside (hl : 1 ≤ l) (hy : ∀ a, DependsOn (Y a) (box l : Set Site)) :
    DependsOn (stencil l m w z Y i n)
      (translated (center 0 l i) (box (wallRadius l n)) : Set Site)ᶜ := by
  intro σ τ he
  funext a
  apply filtered_congr
  intro j _ hj
  exact congrArg (fun x => w a j * (z * x)) (shift_dependsOn (hy a) (center 0 l j)
    (fun x hx => he x fun h => Finset.disjoint_left.mp (avoid hl hj) h hx))

theorem stencil_sub (σ : SpinConfiguration 2) (a : I) :
    (stencil l m w z Y i n σ - stencil l m w z Y i (n+1) σ) a =
      band l m i n (stepWeight i n (w a)) z (Y a) σ := by
  rw [Pi.sub_apply,stencil,stencil,filtered_step]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem stepWeight_bound
    (hw : ∀ a j, j ∈ box m → |w a j| ≤ W/(width m:ℝ)^3)
    (a : I) (j : Site) (hj : j ∈ shell m i n) :
    |stepWeight i n (w a) j| ≤ ((2*W)/(width m:ℝ)^3)/((n:ℝ)+1) := by
  rw [stepWeight,abs_mul]
  refine (mul_le_mul (cut_step _ _) (hw a j (Finset.mem_filter.mp hj).1)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem stencil_norm [Fintype I] (σ : SpinConfiguration 2) :
    ‖stencil l m w z Y i n σ - stencil l m w z Y i (n+1) σ‖ ≤
      ∑ a, |band l m i n (stepWeight i n (w a)) z (Y a) σ| := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
  intro a
  rw [stencil_sub,Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun b => |band l m i n (stepWeight i n (w b)) z (Y b) σ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
