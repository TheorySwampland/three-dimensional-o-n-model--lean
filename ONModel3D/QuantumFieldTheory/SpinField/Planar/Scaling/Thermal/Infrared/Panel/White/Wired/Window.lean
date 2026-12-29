module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Erase
import Mathlib.Tactic.Linarith

/-! Average two ordinary labels after identifying the exterior.
There is one additive term from the two arms to that exterior,
bounded on the same scale as the free window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open StatisticalMechanics PhaseDiagram Filter
open NonGaussian.Bridge (freeGraph response response_mono)
open NonGaussian.Threshold (axial)
open Thermal.Exclusion.Wall.Response.Vector (outside)
open Thermal.Length.Arrival (place place_eq window_bound)
open Thermal.Length.Weak (fixed_nonneg oneRoot_bound remote_of_boundedTwist)
open Thermal.Ring.Patch (fixed)
open Critical (slidingConstant slidingConstant_pos)
open Equator.Window.Ramp.Budget.Trial.Wired.Spread (far unpinned)
open Thermal.Length (in_band)

variable {α C : ℝ}

private theorem add_constant {I J E F L : Type}
    [Fintype I] [Fintype J] [Fintype E] [Fintype F]
    (G : NonGaussian.Bridge.Graph I E) (A : NonGaussian.Bridge.Graph J F)
    (q : J → ℝ) (D : Finset L) (P : L → I) (Q : L → J) (R : ℝ) (hd : D.Nonempty)
    (h : ∀ i ∈ D, ∀ j ∈ D, response A q (Q i) (Q j) ≤ response G 1 (P i) (P j) + R) :
    Thermal.Length.Arrival.window A q D Q ≤ Thermal.Length.Arrival.window G 1 D P + R := by
  have hn : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hd)
  have he := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (h i hi)
  unfold Thermal.Length.Arrival.window
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((D.card:ℝ)^2)⁻¹)).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem window (hC : 1 ≤ C) (ht : Current.BoundedTwist) :
    ∃ D : ℝ, 0 < D ∧ ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → 4096*s ≤ d →
      Power.Row (XY.freeState β) α C d → ∀ᶠ N : ℕ in atTop,
      ∀ q : Option ↥(box N) → ℝ, q ≤ 1 →
        Thermal.Length.Arrival.window (graph β d N) q (box (3*s)) (Length.Weak.sample N) ≤
          D * axial (XY.freeState β) s := by
  obtain ⟨H,hH,hu⟩ := remote_of_boundedTwist ht
  have hc := zero_lt_one.trans_le hC
  have hl := slidingConstant_pos
  refine ⟨(4 * slidingConstant + H^2) * C,by positivity,fun β s d hs hd h => ?_⟩
  have hb := in_band β.property
  filter_upwards [eventually_ge_atTop (3*s)] with N hN
  intro q hq
  let g := freeGraph hb.1.le (box N)
  let S := outside (d+1) N
  let P := place N 0
  have he (i) (hi : i ∈ box (3*s)) : (P i).val = 0 + i :=
    place_eq (fun _ hv => Critical.Cut.box_subset hN (by rwa [zero_add])) i hi
  have hm (i) (hi : i ∈ box (3*s)) : (P i).val ∈ box (3*s) := by
    rwa [he i hi, zero_add]
  have hp (i) (hi : i ∈ box (3*s)) : P i ∉ S :=
    unpinned (Critical.Cut.box_subset (by omega : 3*s ≤ d) (hm i hi))
  have ha (i) (hi : i ∈ box (3*s)) : fixed g (P i) S ≤ H * Length.Weak.level β s :=
    hu β hb s hs N (P i) S fun x hx =>
      (Nat.cast_le.mpr (by omega : s ≤ d)).trans
        (far (by omega : 100*(3*s) ≤ d) (P i) (hm i hi) x hx)
  have hn : (box (3*s)).Nonempty := ⟨0,by simp [Critical.mem_box_norm]⟩
  refine (add_constant g _ q _ P _ ((H * Length.Weak.level β s)^2) hn ?_).trans ?_
  · intro i hi j hj
    refine (response_mono _ hq _ _).trans
      ((oneRoot_bound g S (P i) (P j) (hp i hi) (hp j hj)).trans ?_)
    rw [sq]
    exact add_le_add le_rfl (mul_le_mul (ha j hj) (ha i hi)
      (fixed_nonneg ..) ((fixed_nonneg ..).trans (ha j hj)))
  have hw := window_bound hb (q := 1) le_rfl he hs (by omega : s ≤ 3*s)
  refine (add_le_add hw le_rfl).trans ?_
  rw [mul_pow, mul_assoc _ C, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.density s hs (by omega)).2 (by positivity))
    (mul_le_mul_of_nonneg_left (level_sq_le h hs (by omega)) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
