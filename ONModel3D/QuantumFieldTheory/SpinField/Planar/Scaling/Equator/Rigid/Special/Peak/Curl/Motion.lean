module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Interval
import Mathlib.Tactic.Linarith

/-! Compare observation times on a common wall. The tensor price in the
interval comparison already controls the two discrete differences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical NonGaussian Filter Set
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Discrete.Change.Coarse (trajectory)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (spacing error)
open Real (exp log)
open Linear (Entries)

variable {ν : Grid.Law} {α κ A ξ D : ℝ} {k n : ℕ}

private theorem entries_of_bulk {U : Raw} (h : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (hs : ∀ i j, DependsOn (fun σ => U σ i j) (box n : Set Site))
    (hd : Change.bulk U n ≤ D) : Entries n U D := by
  refine ⟨h,hs,fun i j => le_trans ?_ hd⟩
  rw [Change.bulk]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hj := Finset.single_le_sum (f := fun j => prediction (fun σ => U σ i j) n)
    (fun _ _ => prediction_nonneg ..) (Finset.mem_univ j)
  exact hj.trans (Finset.single_le_sum (f := fun i => ∑ j, prediction (fun σ => U σ i j) n)
    (fun _ _ => Finset.sum_nonneg fun _ _ => prediction_nonneg ..) (Finset.mem_univ i))

theorem tensor_local (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ)) (D : ℝ)
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hδ : ξ < 1/200 * (α/20) * κ) :
    let V := trajectory ν k hk D α κ A
    ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, error ξ t ≤ u →
      let n := ⌊u * exp t⌋₊
      Entries n (V t) (Change.bulk (V t) n) := by
  let g := reportScale α κ
  intro V
  filter_upwards [tendsto_terminal.eventually (hp.length.eventually_ge_atTop 4),
    radius_window hp hA hξ hδ (by norm_num : (0:ℝ) < 102) 2] with t hℓ hf u hu n
  have h₀ := reportScale_pos α κ (terminal t)
  have h₁ := reportScale_le_one α κ (terminal t)
  have hM := depth_one hA h₀ h₁
  have hy := Change.sample_translates hν (Grid.Window.standard k hk) (Grid.heights k D)
    hk hℓ hM (le_refl 102)
  let r := reportRadius g 102 A (terminal t)
  have hrad : Change.radius g (terminal t) ≤ r :=
    Change.radius_le hM h₀ h₁ (by norm_num : (1:ℝ) ≤ 102)
  have hl : 2*r ≤ n := Nat.le_floor
    (hf.trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le))
  exact entries_of_bulk (fun i j => (hy.average _ i j).bounded) (fun i j =>
    dependsOn_box_mono (show r + Change.radius g (terminal t) ≤ n by omega)
      (hy.average _ i j).support) le_rfl

private theorem delta {U V : Raw} {B C : ℝ} (hU : Entries n U B) (hV : Entries n V C)
    (h : 16 * Change.total (U-V) n ≤ D) : Entries n (U-V) D := by
  refine entries_of_bulk (fun i j => (hU.bounded i j).sub (hV.bounded i j))
    (fun i j σ τ e => congrArg₂ (· - ·) (hU.support i j e) (hV.support i j e)) ?_
  have hn : 0 ≤ Change.bulk (U-V) n := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => prediction_nonneg ..)
  linarith only [h,hn,Change.bulk_le_total (U-V) n]

theorem move_curl {V : ℝ → Raw} {E : ℝ → ℝ} (hI : Change.Interval V α κ ξ)
    (hξ : ξ < 1)
    (hb : ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, error ξ t ≤ u →
      let n := ⌊u * exp t⌋₊
      Entries n (V t) (Change.bulk (V t) n))
    (he : ∀ᶠ s : ℝ in atTop, Curled (exp s) (vector (spacing s) (V s)) (E s)) :
    ∃ C > (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ t : ℝ in atTop,
      ∀ s : ℝ, |s-t| ≤ t^ξ →
        Curled (exp s) (vector (spacing s) (V t))
          (E s + C * reportScale α κ (terminal t)^ε) := by
  obtain ⟨C,hC,ht⟩ := Lattice.transfer
  obtain ⟨ε,hε,hi⟩ := hI 1 one_pos
  have hq := eventually_forall_ge_atTop.mpr
    (he.and (hb.and ((tendsto_terminal.eventually ht).and (eventually_ge_atTop (0:ℝ)))))
  have hd : Tendsto (fun t : ℝ => t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  refine ⟨C,hC,ε,hε,?_⟩
  filter_upwards [hi,hb,Change.late hξ 1,hd.eventually hq] with t hi' hb' hl hq' s hs
  obtain ⟨hc,hv,hr,hs'⟩ := hq' s (by linarith only [hl,(abs_le.mp hs).1])
  have hV := hv 1 (Speed.error_le_one hs' _)
  rw [one_mul] at hV
  have hU := hb' (exp (s-t)) (Real.exp_le_exp.mpr (abs_le.mp hs).1)
  rw [← Real.exp_add,sub_add_cancel] at hU
  have hΔ := delta hU hV (hi' s (by rwa [one_mul]))
  have ha : (spacing s).val⁻¹ = exp s := by rw [spacing]; simp [Real.exp_neg]
  exact hr rfl ha hV (Real.rpow_nonneg (reportScale_pos ..).le _) hΔ hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
