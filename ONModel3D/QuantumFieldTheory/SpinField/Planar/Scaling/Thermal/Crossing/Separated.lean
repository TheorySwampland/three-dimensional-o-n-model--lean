module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Wick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Tactic.FinCases

/-! Wick comparison using only one separated two-point value.
No covariance hypothesis for overlapping test functions is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open QFTInfra.Foundation Critical Critical.Interaction
open NonGaussian NonGaussian.Pairing Collision MeasureTheory Filter
open Collision.Split (bump bump_at)
open scoped Topology

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ}

/-- A single axis reading fixes the normalization at every separated
pair, using only similarities at order two. -/
theorem pair_of_axis (hc : Conformal K Δ)
    (hu : K 2 ![0, 0] ![0, Pi.single 0 1] = 1) {x y : Point 2} (hxy : x ≠ y) :
    K 2 ![0, 0] ![x, y] = powerKernel Δ x y := by
  let e : Point 2 := Pi.single 0 1
  have hr : Critical.Interaction.radius e = 1 := by
    norm_num [Critical.Interaction.radius, e, Pi.single_apply, Fin.sum_univ_succ]
  have he : (0 : Point 2) ≠ e := by
    intro h
    have h' := congrFun h 0
    simp [e] at h'
  have hn := sub_ne_zero.mpr hxy.symm
  obtain ⟨A, hA, hv⟩ := UniqueCFT.exists_orthogonal_direction (u := e) hr hn
  have ha := (hc 2 ![0, 0] ![0, e] (Matrix.injective_pair_iff_ne.mpr he)).1
    A x (Critical.Interaction.radius (y - x)) hA (UniqueCFT.radius_pos_of_ne _ hn)
  have hp : (fun i => Critical.Interaction.radius (y - x) • A.mulVec (![0, e] i) + x) =
      ![x, y] := by
    change Critical.Interaction.radius (y - x) • A.mulVec e = y - x at hv
    funext i
    fin_cases i <;> simp [hv]
  have hrad : Critical.Interaction.radius (y - x) = Critical.Interaction.radius (x - y) := by
    rw [← neg_sub x y]
    simp only [Pi.neg_apply, neg_sq, Critical.Interaction.radius]
  change K 2 ![0, 0] ![0, e] = 1 at hu
  rw [hp] at ha
  simpa only [hrad, Nat.cast_ofNat, hu, mul_one, powerKernel] using ha

private theorem axis_pair_limit (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K)
    {x : Config 2 4} (hx : Function.Injective x) (l : Fin 4 → Fin 2)
    {i j : Fin 4} (hij : i ≠ j) :
    Tendsto (fun k => sameColor l (axisKernel σ (fun p => bump (x p) k)) i j)
      atTop (𝓝 (sameColor l (fun a b => K 2 ![0, 0] ![x a, x b]) i j)) := by
  by_cases hl : l i = l j
  · simp only [sameColor, hl, ite_true]
    have ht := FirstZero.Ball.word_limit hm hk ![0, 0] (Matrix.injective_pair_iff_ne.mpr (hx.ne hij))
      (F := fun k => ![bump (x i) k, bump (x j) k]) Rotation.radius_tendsto (by
        intro k p
        fin_cases p <;> exact bump_at _ _)
    simpa only [FirstZero.Ball.RealWord, mixedMoment, axisKernel, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] using! ht
  · simp only [sameColor, hl, ite_false]
    exact tendsto_const_nhds

theorem separated_wick (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K)
    (hw : WordBound σ) (hc : Conformal K Δ) (hu : K 2 ![0, 0] ![0, Pi.single 0 1] = 1)
    (l : Fin 4 → Fin 2) (x : Config 2 4) (hx : Function.Injective x) :
    K 4 l x ≤ wickSum (sameColor l (fun i j => powerKernel Δ (x i) (x j))) := by
  let F (k : ℕ) (p : Fin 4) := bump (x p) k
  have ht (i j : Fin 4) (hij : i ≠ j) : Tendsto
      (fun k => sameColor l (axisKernel σ (F k)) i j) atTop
      (𝓝 (sameColor l (fun a b => powerKernel Δ (x a) (x b)) i j)) := by
    simpa only [sameColor, pair_of_axis hc hu (hx.ne hij), F] using
      axis_pair_limit hm hk hx l hij
  have hwk := (((ht 0 1 (by decide)).mul (ht 2 3 (by decide))).add
    ((ht 0 2 (by decide)).mul (ht 1 3 (by decide)))).add
    ((ht 0 3 (by decide)).mul (ht 1 2 (by decide)))
  refine le_of_tendsto_of_tendsto
    (FirstZero.Ball.word_limit hm hk l hx (F := F) Rotation.radius_tendsto
      (fun k i => bump_at (x i) k)) hwk (Eventually.of_forall fun k => ?_)
  have h := (hw.comparison l (f := F k) fun i => (bump_at (x i) k).nonneg).2
  rw [pairSum_four] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
