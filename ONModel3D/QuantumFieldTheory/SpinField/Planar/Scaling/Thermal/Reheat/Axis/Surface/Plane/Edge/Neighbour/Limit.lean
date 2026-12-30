module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Column

/-! Replace a strongly convergent interior reading inside an arbitrary
weak exterior coefficient, and pass the result to cylinder vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Plane (rowOn atom)
open Light.Edge (Reduced eventually_row eventually_bits rowOutside rowOutside_dagger
  rowOutside_smooth rowOutside_commute rowOn_dagger chain dagger_chain bound_product
  budget tendsto_budget avoid row_reduced)
open Ultra
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] restrict sampleAtom

variable {W : Ultrafilter (ℕ × ℕ)} {B : Finset Sweep.Site} {i : ℕ}
  {s t : Finset Bit} {X Y : operators Wave.Layer} {K J : ℝ} {d : ℕ}

open Light.Edge (inner_limit_replace move_column)

set_option maxHeartbeats 800000 in
/-- A local reading converging strongly through the restrictions can be replaced
by its whole-plane action inside the exterior weak limit. -/
theorem rowWeak_act (β : Band) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (Y : Ultra.operators Wave.Layer)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (T : Whole β →L[ℂ] Whole β)
    (hT : ∀ x : Whole β, Tendsto (fun q : ℕ × ℕ =>
      ‖Light.Edge.Coarse.act (block d B) (N q) (i, q) (restrict β (i, q) x) -
        restrict β (i, q) (T x)‖) W (𝓝 0)) (x y : Whole β) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict β (i, q) x, Y.val (i, q)
      (Light.Edge.Coarse.act (block d B) (N q) (i, q) (restrict β (i, q) y))⟫_ℂ)
      W (𝓝 ⟪x, rowWeak β W i Y (T y)⟫_ℂ) := by
  let R (q : ℕ × ℕ) := restrict β (i, q)
  let a (q : ℕ × ℕ) := Light.Edge.Coarse.act (block d B) (N q) (i, q) (R q y)
  let b (q : ℕ × ℕ) := R q (T y)
  have hbase : Tendsto (fun q => ‖a q - b q‖) W (𝓝 0) := hT y
  obtain ⟨K, hK⟩ := Y.property
  have hY : Tendsto (fun q => ‖Y.val (i, q) (a q) - Y.val (i, q) (b q)‖) W (𝓝 0) := by
    refine squeeze_zero (g := fun q => K * ‖a q - b q‖)
      (fun _ => norm_nonneg _) (fun q => ?_) ?_
    · rw [← map_sub]
      exact ((Y.val (i, q)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hK (i, q)) (norm_nonneg _))
    · simpa only [mul_zero] using hbase.const_mul K
  exact inner_limit_replace (E := fun q : ℕ × ℕ => Wave.Layer (i, q))
    (x := fun q => R q x) (y := fun q => Y.val (i, q) (a q))
    (y' := fun q => Y.val (i, q) (b q)) (C := ‖x‖)
    (fun q => Coarse.restrict_le (i, q) x) hY (rowWeak_inner β W i Y x (T y))

set_option maxHeartbeats 800000 in
/-- With no exterior factor, the same strong replacement gives the
whole-plane matrix element of the limiting local reading. -/
theorem row_act_inner (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (i : ℕ)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (T : Whole β →L[ℂ] Whole β)
    (hT : ∀ x : Whole β, Tendsto (fun q : ℕ × ℕ =>
      ‖Light.Edge.Coarse.act (block d B) (N q) (i, q) (restrict β (i, q) x) -
        restrict β (i, q) (T x)‖) W (𝓝 0)) (x y : Whole β) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict β (i, q) x,
      Light.Edge.Coarse.act (block d B) (N q) (i, q) (restrict β (i, q) y)⟫_ℂ)
      W (𝓝 ⟪x, T y⟫_ℂ) := by
  have hreturn := (return_limit β (pure i) (T y)).comp (eventually_row hW i)
  have hlim : Tendsto (fun q : ℕ × ℕ => ⟪restrict β (i, q) x,
      restrict β (i, q) (T y)⟫_ℂ) W (𝓝 ⟪x, T y⟫_ℂ) := by
    refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hreturn).congr fun q => ?_
    change ⟪x, (restrict β (i, q)).adjoint (restrict β (i, q) (T y))⟫_ℂ = _
    exact ContinuousLinearMap.adjoint_inner_right (restrict β (i, q)) _ _
  exact inner_limit_replace (E := fun q : ℕ × ℕ => Wave.Layer (i, q))
    (x := fun q => restrict β (i, q) x)
    (y := fun q => Light.Edge.Coarse.act (block d B) (N q) (i, q) (restrict β (i, q) y))
    (y' := fun q => restrict β (i, q) (T y)) (C := ‖x‖)
    (fun q => Coarse.restrict_le (i, q) x) (hT y) hlim

theorem cylinder_limit (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (i : ℕ)
    (F : ∀ q : ℕ × ℕ, Wave.Layer (i,q) →L[ℂ] Wave.Layer (i,q))
    {K : ℝ} (hF : ∀ q, ‖F q‖ ≤ K) (z : Row s) (w : Row t) {b : ℂ}
    (h : Tendsto (fun q => ⟪restrict β (i,q) (atom (XY.freeState β) z),
        F q (restrict β (i,q) (atom (XY.freeState β) w))⟫_ℂ) W (𝓝 b)) :
    Tendsto (fun q => ⟪sampleAtom β (i,q) z,F q (sampleAtom β (i,q) w)⟫_ℂ) W (𝓝 b) := by
  exact move_column (E := fun q => Wave.Layer (i,q)) F
    (fun q => restrict β (i,q) (atom (XY.freeState β) z)) (fun q => restrict β (i,q) (atom (XY.freeState β) w))
    (fun q => sampleAtom β (i,q) z) (fun q => sampleAtom β (i,q) w) hF
    (fun q => Coarse.restrict_le (i,q) (atom (XY.freeState β) w))
    ((eventually_bits hW s i).mono fun q hq => norm_sampleAtom_le β (i,q) hq z)
    ((atom_limit β (pure i) z).comp (eventually_row hW i))
    ((atom_limit β (pure i) w).comp (eventually_row hW i)) h

theorem chain_inner (β : Band) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (Y X : operators Wave.Layer) (x y : Whole β) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict β (i,q) x,
      Y.val (i,q) (X.val (i,q) (restrict β (i,q) y))⟫_ℂ) W (𝓝 ⟪x,rowWeak β W i (chain Y X) y⟫_ℂ) :=
  rowWeak_inner β W i (chain Y X) x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
