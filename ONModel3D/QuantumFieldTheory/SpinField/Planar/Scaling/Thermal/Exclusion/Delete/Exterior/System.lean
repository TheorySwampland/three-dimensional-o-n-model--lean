module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Finite

/-! A common physical realization for the exterior and the moving
subreadings. The terminal maps are determined by the unit time step,
the dilations and the inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (borel Priced Tested Projection)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {K : Family N Detection.Positive.Axial.width}
    {d b B y s : ℝ} {ξ : ℝ → P.E} {T : ℝ → P.E →L[ℝ] P.E}
open Detection.Mixing (spin Action PositivePlane Order SimpleBottom Observed averaged)
open Detection.Positive.Cross (wave inner_move)

variable {C : Frame P l} {χ : P.Charge} {v : P.E} {Q : ℝ × ℕ × ι → Wall.Pair}
    {U : P.E →L[ℝ] P.E}
open Detection.Mixing (Transport Doubling RegularHeat pull Advances Local distance factor factor_pos)
variable [CompleteSpace P.E] {S : Motion P} {J : ℕ} {ψ : P.Charge} {p r : ι → ℕ}

/-- Only the first observation plane carries the local estimates.
The physical spacing is fixed but the lattice approximation may vary. -/
structure System (C : Frame P l) (S : Motion P) (N : ι → ℕ) (J : ℕ) (B : ℝ) : Prop where
  start : 3 ≤ J
  price : 0 < B
  positive : PositivePlane C
  step : ∀ z : P.E, ∀ k : ι → ℕ, Tendsto (fun i => (k i:ℝ)/N i) l (𝓝 1) →
    Advances C C k z (S.H z)
  double : Doubling C N S.terminal
  exterior : ∀ s > (0:ℝ), ∀ r : ι → ℕ, Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s) →
    ∀ p : ι → ℕ, Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 (factor J*s)) →
      Tested C (S.terminal (factor J*s)) r p B
  pure : ∀ s > (0:ℝ), ∀ r : ι → ℕ, Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s) →
    Local C r (fun i => distance (r i) J)

namespace System

variable (h : System C S N J B)
include h

theorem separated : 8 < factor J := by
  have hm := Detection.Mixing.factor_mono h.start
  exact lt_of_lt_of_le (by norm_num [factor]) hm

theorem contraction [l.NeBot] (hn : Tendsto N l atTop) (z : P.E) :
    ‖S.H z‖ ≤ ‖z‖ := by
  refine (h.step z N ?_).contract
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  exact (div_self (by positivity : (N i:ℝ) ≠ 0)).symm

theorem axis (hn : Tendsto N l atTop) (hf : S.Forward d v) : Axis C S.terminal (S.orbit d v) N d (factor J) B := by
  refine hf.axis h.separated h.price ?_
  intro s hs
  exact h.exterior _ hs _ (radius_limit hn hs)
    _ (radius_limit hn (mul_pos (factor_pos _) hs))

end System

theorem plate_limit (hr : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s)) (J : ℕ) :
    Tendsto (fun i => (distance (r i) J:ℝ)/N i) l (𝓝 (factor J*s)) := by
  simpa only [Detection.Mixing.cast_distance,mul_div_assoc] using hr.const_mul (factor J)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
