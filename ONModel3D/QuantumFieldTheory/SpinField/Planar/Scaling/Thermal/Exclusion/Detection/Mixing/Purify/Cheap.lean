module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mirror

/-! Both pinning costs approach one as the geometric gaps grow.
This uses the one-end power estimate without invariance of either
observable under any internal symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical Topology
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg gibbsAverage)
open Stress.Fixed.Construction (cubeWall freeCube prediction_wall)
open Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)

variable {r m R k : ℕ} {σ C K d M ε : ℝ} {F G H : Observable}

def charge (σ C : ℝ) (k : ℕ) := C * ((5:ℝ)/k)^σ

theorem separated {s t : ℕ} (h : Thin.PowerOne σ C K) (hσ : 0 < σ) (hC : 0 < C)
    (hk : 9 ≤ k) (hK : 5*K ≤ k) (hs : 0 < s) (ht : k*s ≤ 5*t)
    {S : Finset Site} (hS : S ⊆ box s) (Λ : Finset Site) :
    Angle.UniformCross Λ S (cubeWall t) (charge σ C k) := by
  have ht' : 0 < t := by
    have := Nat.mul_pos (show 0 < k by omega) hs
    omega
  have hu : (k:ℝ)*s ≤ 5*t := by exact_mod_cast ht
  have hv : K*s ≤ t := by linarith only [hu,mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg s)]
  refine (h _ _ hs hv 0 Λ _ _ (fun _ hx => by rw [sub_zero]; exact mem_box_norm.mp (hS hx))
    (fun _ hy => by rw [sub_zero,Thin.wall_norm hy])).mono ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hσ.le) hC.le
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  exact hu

theorem charges (h : Thin.PowerOne σ C K) (hσ : 0 < σ) (hC : 0 < C)
    (hk : 9 ≤ k) (hK : 5*K ≤ k) (hr : 0 < r) (hm : m = k*r) (hR : R = k*m)
    (b : Bool) :
    Cost betaChi (cut m R b) (endpoints r R b) (seam m b)
      (Real.exp (2 * charge σ C k)) := by
  have hm' : r ≤ m := hm ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hR' : 8*m < R := hR ▸ Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hd := (annulus hr hm' hR').disjoint b
  cases b
  · have h₁ : k*(4*m+1) ≤ 5*R := by
      rw [hR,mul_left_comm 5]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (Angle.uniformCross_swap (separated h hσ hC hk hK (by omega) h₁
      (show cubeWall (4*m+1) ⊆ box (4*m+1) from Finset.sdiff_subset) (cut m R false))).cost hd
  · exact (separated h hσ hC hk hK hr (show k*r ≤ 5*(4*m) by omega)
      (Finset.Subset.refl _) (cut m R true)).cost hd

theorem cheap (ht : Current.BoundedTwist) (he : 0 < ε) :
    ∃ k ≥ 9, ∃ d : ℝ, 1 ≤ d ∧ d ≤ 1+ε ∧
      ∀ r : ℕ, 0 < r → Dominated r (k*r) (k*(k*r)) d := by
  obtain ⟨σ,C,K,hσ,hC,_,h,_⟩ := Thin.power ht
  have hs : 0 < σ := by linarith
  have hl : Tendsto (fun k : ℕ => (5:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (charge σ C) atTop (𝓝 0) := by
    have hv := (hl.rpow_const (p := σ) (Or.inr hs.le)).const_mul C
    rw [Real.zero_rpow hs.ne',mul_zero] at hv
    exact hv
  let d k := Real.exp (2 * charge σ C k)
  have hv : Tendsto d atTop (𝓝 1) := by
    simpa only [mul_zero,Real.exp_zero] using (hu.const_mul 2).rexp
  have hw := hv.mul hv
  rw [one_mul] at hw
  obtain ⟨k,hk,hK,hd⟩ := ((eventually_ge_atTop 9).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (5*K)).and
      (hw.eventually_le_const (lt_add_of_pos_right _ he)))).exists
  have hd' : 1 ≤ d k := Real.one_le_exp (by unfold charge; positivity)
  exact ⟨k,hk,_,one_le_mul_of_one_le_of_one_le hd' hd',hd,fun r hr =>
    dominate hr (Nat.le_mul_of_pos_left _ (by omega))
      (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      (Real.exp_pos _) (charges h hs hC hk hK hr rfl rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
