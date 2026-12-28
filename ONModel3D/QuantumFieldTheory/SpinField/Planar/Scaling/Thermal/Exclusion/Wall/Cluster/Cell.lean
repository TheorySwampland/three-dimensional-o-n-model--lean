module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Cell

/-! Payment for each purely thermal residual group. The tree root
keeps its own neighbour radius, which is needed before summing over all
positions in the ring. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Cumulant (Near corrected branch)
open Thermal.Dose.Prediction (Local Single observe radius shell_large shell_single
  scale_active scale_inactive)
open Thermal.Dose.Induction (fee pay half_scale thermal_local thermal_single small_cost)
open Stress.Fixed (prediction)

variable {I : Type} [Fintype I] [DecidableEq I] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {n J k : ℕ} {a C H U D A η : ℝ}
  {x : I → LatticeBond} {r : I → ℝ} {S : Finset I} {z : I}

theorem cell (hn : 0 < n) (ha : 0 ≤ a) (hC : 0 < C)
    (hD : 1 ≤ D) (hc : C * H ≤ D) (hu : U ≤ D)
    (hl : Local ν T 1 n J k a H) (hs : Single ν T 1 n J a U)
    (hk : 0 < k) (hb : 64 * (k : ℝ) ≤ A) (hη : 0 < η)
    (hr : Near n J x r) (hS : S.card ≤ J) (hz : z ∈ S) :
    let F := observe (x z).1 (corrected ν T 1 n J x S)
    let m := radius A η x r S
    ∃ t : Thermal.Dose.Cumulant.Tree I, t.Fits S ∧
      (k ≤ m → C * prediction F m ≤ fee k η a D ^ S.card * branch n a x r t S) ∧
      (m < k → ∀ σ, |F σ| ≤ fee k η a D ^ S.card * branch n a x r t S) := by
  have half (i : I) : r i ≤ 2 * r i := by linarith only [(hr.1 i).1]
  dsimp only
  by_cases h : k ≤ radius A η x r S
  · obtain ⟨t,ht,hp⟩ := thermal_local (x := x) hl hS hz h
      (fun _ hi _ hj => shell_large hk hb h hi hj)
    refine ⟨t,ht,fun _ => ?_,fun h' => (h'.not_ge h).elim⟩
    have hscale := (half_scale hk hη (half t.root)).trans (scale_active hk h ht.1)
    refine pay hn hk hη ha (zero_le_one.trans hD) (hr.1 t.root).1 hscale ht ?_
    refine (mul_le_mul_of_nonneg_left hp hC.le).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (small_cost ht hD hc) (Real.exp_pos _).le) (Real.exp_pos _).le
  · have hh := lt_of_not_ge h
    have hscale := (half_scale hk hη (half z)).trans (scale_inactive hk hh hz)
    obtain rfl := shell_single hk hb hh hz
    let t : Thermal.Dose.Cumulant.Tree I := ⟨z,id,fun _ => 0⟩
    have ht : t.Fits {z} := by simp [Thermal.Dose.Cumulant.Tree.Fits,t]
    refine ⟨t,ht,fun h' => (h h').elim,fun _ σ => ?_⟩
    refine pay hn hk hη ha (zero_le_one.trans hD) (hr.1 z).1 hscale ht ?_
    have ht' : t.product n a x {z} = 1 := by
      simp [Thermal.Dose.Cumulant.Tree.product,Thermal.Dose.Cumulant.Tree.link,t]
    rw [ht',mul_one]
    exact (thermal_single hs x z _).trans
      (mul_le_mul_of_nonneg_right (small_cost ht hD hu) (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster
