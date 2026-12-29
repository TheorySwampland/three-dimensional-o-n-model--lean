module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Strong

/-! # Limits of row matrix elements with a varying local digit matrix -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Equator.Plane (block block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {W : Ultrafilter (ℕ × ℕ)} {Y : Ultra.operators Wave.Layer} {i : ℕ}
  {B : Finset UniqueCFT.Entropy.Sweep.Site} {d : ℕ}

theorem rowOutside_commute_act (hY : rowOutside W Y i B)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ) :
    ∀ᶠ q : ℕ × ℕ in W, Commute (Y.val (i, q)) (Coarse.act (block d B) (N q) (i, q)) := by
  filter_upwards [hY, (digits_row hW).eventually (eventually_ge_atTop d),
    eventually_bits hW (block d B) i] with q hq hd hfit
  obtain ⟨s, hdis, hs, M, hM⟩ := hq
  rw [hM, Coarse.act_of_subset (N q) hfit]
  exact Wave.disjoint_commute (hdis.mono_right (block_mono hd (Finset.Subset.refl _))) hs hfit M (N q)

private theorem inner_limit_replace {J : Type*} {E : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    {l : Filter J} {x y y' : ∀ j, E j} {C : ℝ} (hx : ∀ j, ‖x j‖ ≤ C)
    (hy : Tendsto (fun j => ‖y j - y' j‖) l (𝓝 0)) {z : ℂ}
    (hz : Tendsto (fun j => ⟪x j, y' j⟫_ℂ) l (𝓝 z)) :
    Tendsto (fun j => ⟪x j, y j⟫_ℂ) l (𝓝 z) := by
  have he : Tendsto (fun j => ⟪x j, y j⟫_ℂ - ⟪x j, y' j⟫_ℂ) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun j => C * ‖y j - y' j‖)
      (fun _ => norm_nonneg _) (fun j => ?_) ?_
    · rw [← inner_sub_right]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx j) (norm_nonneg _))
    · simpa only [mul_zero] using hy.const_mul C
  simpa only [sub_add_cancel, zero_add] using he.add hz

set_option maxHeartbeats 800000 in
/-- A local reading converging strongly through the restrictions can be replaced
by its whole-plane action inside the exterior weak limit. -/
theorem rowWeak_act (ν : ProbabilityMeasure Config) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (Y : Ultra.operators Wave.Layer)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (T : Plane.Whole ν →L[ℂ] Plane.Whole ν)
    (hT : ∀ x : Plane.Whole ν, Tendsto (fun q : ℕ × ℕ =>
      ‖Coarse.act (block d B) (N q) (i, q) (Plane.restrict ν (i, q) x) -
        Plane.restrict ν (i, q) (T x)‖) W (𝓝 0)) (x y : Plane.Whole ν) :
    Tendsto (fun q : ℕ × ℕ => ⟪Plane.restrict ν (i, q) x, Y.val (i, q)
      (Coarse.act (block d B) (N q) (i, q) (Plane.restrict ν (i, q) y))⟫_ℂ)
      W (𝓝 ⟪x, rowWeak ν W i Y (T y)⟫_ℂ) := by
  let R (q : ℕ × ℕ) := Plane.restrict ν (i, q)
  let a (q : ℕ × ℕ) := Coarse.act (block d B) (N q) (i, q) (R q y)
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
    (fun q => Coarse.restrict_le (i, q) x) hY (rowWeak_inner ν W i Y x (T y))

set_option maxHeartbeats 800000 in
/-- With no exterior factor, the same strong replacement gives the
whole-plane matrix element of the limiting local reading. -/
theorem row_act_inner {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (i : ℕ)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (T : Plane.Whole ν →L[ℂ] Plane.Whole ν)
    (hT : ∀ x : Plane.Whole ν, Tendsto (fun q : ℕ × ℕ =>
      ‖Coarse.act (block d B) (N q) (i, q) (Plane.restrict ν (i, q) x) -
        Plane.restrict ν (i, q) (T x)‖) W (𝓝 0)) (x y : Plane.Whole ν) :
    Tendsto (fun q : ℕ × ℕ => ⟪Plane.restrict ν (i, q) x,
      Coarse.act (block d B) (N q) (i, q) (Plane.restrict ν (i, q) y)⟫_ℂ)
      W (𝓝 ⟪x, T y⟫_ℂ) := by
  have hreturn := (Plane.return_limit hν (pure i) (T y)).comp (eventually_row hW i)
  have hlim : Tendsto (fun q : ℕ × ℕ => ⟪Plane.restrict ν (i, q) x,
      Plane.restrict ν (i, q) (T y)⟫_ℂ) W (𝓝 ⟪x, T y⟫_ℂ) := by
    refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hreturn).congr fun q => ?_
    change ⟪x, (Plane.restrict ν (i, q)).adjoint (Plane.restrict ν (i, q) (T y))⟫_ℂ = _
    exact ContinuousLinearMap.adjoint_inner_right (Plane.restrict ν (i, q)) _ _
  exact inner_limit_replace (E := fun q : ℕ × ℕ => Wave.Layer (i, q))
    (x := fun q => Plane.restrict ν (i, q) x)
    (y := fun q => Coarse.act (block d B) (N q) (i, q) (Plane.restrict ν (i, q) y))
    (y' := fun q => Plane.restrict ν (i, q) (T y)) (C := ‖x‖)
    (fun q => Coarse.restrict_le (i, q) x) (hT y) hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
