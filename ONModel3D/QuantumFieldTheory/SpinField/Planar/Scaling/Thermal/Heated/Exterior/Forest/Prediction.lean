module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Single-box estimates for a remaining group of at most K labels.
The spin colour is chosen independently for each group. The radius
charge is paid by the root of its local tree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

open Critical NonGaussian Finset
open Thermal.Dose.Cumulant (Tree Low branch Near mark Separated)
open Thermal.Dose.Induction (fee fee_pos pay half_scale small_cost)
open Thermal.Dose.Prediction (radius scale scale_active scale_inactive shell_large shell_single)
open Thermal.Dose.Transport (Sharp Point Control body legs price)
open Stress.Fixed (prediction)

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
    {R M K k : ℕ} {a B η c D H U W : ℝ} {x : I → LatticeBond}
    {r : I → ℝ} {A : Finset I} {z : I}

theorem local_prediction (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hk : 0 < k) (ha : 0 ≤ a) (hc : 0 < c) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hD : 1 ≤ D) (hd : c*H*W ≤ D) (hu : U*W ≤ D)
    (hw : Control ν a W) (hs : Sharp ν T M R K k a H) (hp : Point ν T M R K U)
    (hb : 64 * (k:ℝ) ≤ B) (hη : 0 < η) (hr : Near R K x r)
    (hA : A.card ≤ K) (hz : z ∈ A) (q : I → Prop) [DecidablePred q] (j : Fin 2) :
    let F := body ν T M R K x q true j A z
    let m := radius B η x r A
    ∃ t : Dose.Cumulant.Tree I, t.Fits A ∧
      (k ≤ m → c * prediction F m ≤ (fee k η a D)^A.card * branch R a x r t A) ∧
      (m < k → ∀ σ, |F σ| ≤ (fee k η a D)^A.card * branch R a x r t A) := by
  dsimp only
  have hD' := zero_le_one.trans hD
  by_cases h : k ≤ radius B η x r A
  · obtain ⟨t,ht,he⟩ := hs x q true j A hA z hz _ h
      (fun _ hi _ hj => shell_large hk hb h hi hj)
    refine ⟨t,ht,fun _ => ?_,fun h' => (h'.not_ge h).elim⟩
    have hd' := (hr.1 t.root).1
    have hcut := (half_scale hk hη (by linarith only [hd'] : r t.root ≤ 2*r t.root)).trans
      (scale_active hk h ht.1)
    refine pay hR hk hη ha hD' hd' hcut ht ?_
    have ht' : 0 ≤ t.product R a x A := (Real.exp_pos _).le
    have hv := hw.bound hν ha hR (hk.trans_le h) (legs q true A)
    refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hv
      (mul_nonneg hH ht'))) hc.le).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (small_cost ht hD hd) ht') (Real.exp_pos _).le)
  have h' := lt_of_not_ge h
  have hd' := (hr.1 z).1
  have hcut := (half_scale hk hη (by linarith only [hd'] : r z ≤ 2*r z)).trans
    (scale_inactive hk h' hz)
  obtain rfl := shell_single hk hb h' hz
  let t : Dose.Cumulant.Tree I := ⟨z,id,fun _ => 0⟩
  have ht : t.Fits {z} := by simp [Tree.Fits,t]
  refine ⟨t,ht,fun hm => (h hm).elim,fun _ σ => ?_⟩
  refine pay hR hk hη ha hD' hd' hcut ht ?_
  rw [show t.product R a x {z} = 1 by simp [Tree.product,Tree.link,t],mul_one]
  have hv := hw.bound hν ha hR zero_lt_one (legs q true {z})
  refine (hp x q true j z σ).trans ((mul_le_mul_of_nonneg_left hv hU).trans ?_)
  rw [← mul_assoc,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (small_cost ht hD hu) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
