module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Exterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from the free prediction to the conditional densities used
in the experiment. The chosen radius is a multiple of eight, and
the entire family is charged against one deletion constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost cost_inner)
open Relay.Collar (localLaw)
open Relay.Recover (response Tests)
open Finset

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

theorem recovered (hν : IsFreeBoundaryState betaChi ν) {d : ℕ} (hu : u ∈ box s)
    (hx : Family ν r X) (hs : r+b*s ≤ n-1)
    (hn : 2 ≤ n) (hd : n ≤ d) (hc : 0 < C)
    (h : Cost betaChi (box (4*n)) (box n) (cubeWall (4*n)) C) (o : Site) :
    (∫ σ, ∑ i, |((fwdDiff u)^[b] (response o d (X i) σ)) 0|
      ∂(localLaw o d).toMeasure) ≤ C * predictionSum X u b n := by
  have hi (i : ι) : IsBoundedObservable (jump u b (X i)) :=
    .of_continuous (continuous_jump (hx.continuous i) b u)
  have ht (i : ι) (_ : i ∈ univ) :
      Integrable (fun σ => |gibbsAverage (move o (box d)) (jump u b (X i) ∘ shift o) σ|)
        (localLaw o d).toMeasure :=
    (((hi i).translate o).gibbsAverage _ |>.integrable _).abs
  simp_rw [derivative_zero (hx.continuous _)]
  rw [integral_finsetSum _ ht,predictionSum,mul_sum]
  exact sum_le_sum fun i _ => exterior hn hd hc h (hi i)
    ((jump_support (hx.inBox i) hν hu b).enlarge hs).dependsOn o

private theorem factor (a : Growth ν α C) {A M : ℝ} (hA : 0 < A) (hM : 0 < M)
    (l r b : ℕ) {d : ℕ} (hn : 1 ≤ n) (hd : n ≤ d) (hd' : d ≤ 4*n) :
    M * (A * ((l:ℝ)/n)^b * (amplitude ν n / amplitude ν r)) ≤
      (M*A*4^b*(C*4^2)) * ((l:ℝ)/d)^b * (amplitude ν d / amplitude ν r) := by
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hw : 0 < (d:ℝ) := Nat.cast_pos.mpr (hn.trans hd)
  have hp : (l:ℝ)/n ≤ 4*((l:ℝ)/d) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hv hw,mul_comm 4,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd') (Nat.cast_nonneg _)
  have hr := div_pos (amplitude_pos a.free n) (amplitude_pos a.free r)
  have ht := compare_ratio a hn hd hd' r
  push_cast at ht
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp b) hA.le)
    ht hr.le (by positivity)) hM.le).trans_eq ?_
  rw [mul_pow]
  ring

theorem tests (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hm : Mirrors ν k B) (hk : 1 ≤ k) (hb : 1 ≤ B) (b : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ Tests ν b A := by
  obtain ⟨M,hM,hcost⟩ := cost_inner ht
  obtain ⟨A,hA,h⟩ := bounds a ht hm hk hb b
  refine ⟨max 1 (M*A*4^b*(C*4^2)),le_max_left ..,?_⟩
  intro o r d s hr hd hb u hu ι _ X hx
  let n := d / 16
  have hn : 2 ≤ n := by unfold n; omega
  have hp : 2 ≤ 8*n := by omega
  have ht : 8*n ≤ d := by unfold n; omega
  have hs : d ≤ 4*(8*n) := by unfold n; omega
  have hl : r + b*s ≤ n := by
    unfold n
    rw [mul_assoc] at hb
    omega
  have hd' := div_pos (amplitude_pos a.free d) (amplitude_pos a.free r)
  refine (recovered a.free hu hx (by omega : r+b*s ≤ 8*n-1)
    hp ht hM (hcost _ hp) o).trans ?_
  refine (mul_le_mul_of_nonneg_left (h hr hn hl hu hx) hM.le).trans ?_
  exact (factor a hA hM _ _ b (by omega : 1 ≤ 8*n) ht hs).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hd'.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
