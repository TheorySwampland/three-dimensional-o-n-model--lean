module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Signal
import Mathlib.Tactic.Ring

/-! Measure the trace with the first spatial component of the same
lattice divergence used in the magnetic speed estimate. The terminal
free wall pays for each term, with no tensor smoothness requirement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Collision Filter NonGaussian
open Trace (mesh)
open Peak.Wall (terminal)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction.Mesh (Local)
open Selection.Observation.Estimate.Discrete (Raw vector signal local_vector bounded_vector)
open scoped Topology

def stamp (j : ℕ) := -Real.log (mesh j).val

theorem stamp_limit : Tendsto stamp atTop atTop :=
  Selection.Speed.tendsto_neg_log Trace.vanishing

theorem stamp_terminal (j : ℕ) : terminal (stamp j) = j+1 := by
  rw [stamp,terminal,Real.exp_neg,Real.exp_log (mesh j).property]
  simp only [mesh,reciprocal,inv_inv,Nat.floor_natCast]

def component (V : ℝ → Raw) (j : ℕ) : Observable := vector (mesh j) (V (stamp j)) 1

theorem component_le (V : ℝ → Raw) (j : ℕ) :
    prediction (component V j) (j+1) ≤ signal V (stamp j) := by
  unfold signal component stamp
  rw [Selection.Speed.spacing_neg_log]
  rw [show terminal (-Real.log (mesh j).val) = j+1 from stamp_terminal j]
  exact Finset.single_le_sum (f := fun i => prediction (vector (mesh j) (V (stamp j)) i) (j+1))
    (fun _ _ => prediction_nonneg ..) (Finset.mem_univ 1)

variable {ν : State} {V : ℝ → Raw} {R : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hV : ∀ᶠ t in atTop, ∃ r B, Local ν (V t) r B ∧ r+1 ≤ terminal t ∧
      ∀ i j, IsBoundedObservable (fun σ => V t σ i j))

include hν hV

theorem component_local : ∀ᶠ j in atTop, IsBoundedObservable (component V j) ∧
    DependsOn (component V j) (box (j+1) : Set Site) := by
  filter_upwards [stamp_limit.eventually hV] with j hj
  obtain ⟨r,B,hU,hr,hb⟩ := hj
  rw [stamp_terminal] at hr
  exact ⟨bounded_vector hb (mesh j) 1,
    (Stress.Fixed.Construction.Displacement.InBox.enlarge
      (local_vector hν hU (mesh j) 1) hr).dependsOn⟩

/-- The finitely many initial indices may all use the first admissible ray. -/
theorem mirrors (R : ℕ → ℕ) :
    ∃ M : ℕ → Trace.Mirror ν, ∀ᶠ j in atTop,
      (M j).axis = Trace.Sparse.axis ∧ (M j).level = 0 ∧
      (M j).trace.value = forceRay (j+1) (R j) (mesh j) (component V j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (component_local hν hV)
  choose M hM using fun j => realize ν (hN (max N j) (le_max_left ..)).1
    (hN (max N j) (le_max_left ..)).2 (R (max N j)) (mesh (max N j))
  refine ⟨M,?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  simpa only [max_eq_right hj] using hM j

theorem estimate {e : Trace.Experiment ν}
    (hm : ∀ᶠ j in atTop, (e.mirror j).axis = Trace.Sparse.axis ∧ (e.mirror j).level = 0 ∧
      (e.mirror j).trace.value = forceRay (j+1) (R j) (mesh j) (component V j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ((delayed hν 64 e).band j).heat ≤
      (C * ((mesh j).val * R j * signal V (stamp j)))^2 := by
  obtain ⟨C,hC,h⟩ := long_bound hν
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [component_local hν hV,hm] with j hj he
  rw [heat]
  refine (h _ (Nat.succ_pos j) _ hj.1 hj.2 (R j) (mesh j) _ he.1 he.2.1 he.2.2).trans ?_
  have ha : 0 < (mesh j).val := (mesh j).property
  have hz : 0 ≤ 6*(mesh j).val * R j * C := by positivity
  refine pow_le_pow_left₀ (mul_nonneg hz (prediction_nonneg ..)) ?_ 2
  exact (mul_le_mul_of_nonneg_left (component_le V j) hz).trans_eq (by ring)

theorem measured {S : LatticeFamily} {p : RealTest} {e : Trace.Experiment ν}
    (hS : IsRawField S) (hp : p ≠ 0) (hw : e.Covers S p)
    (hm : ∀ᶠ j in atTop, (e.mirror j).axis = Trace.Sparse.axis ∧ (e.mirror j).level = 0 ∧
      (e.mirror j).trace.value = forceRay (j+1) (R j) (mesh j) (component V j))
    (hs : Tendsto (fun j => (mesh j).val * R j * signal V (stamp j)) atTop (𝓝 0)) :
    Measured ν S p := by
  obtain ⟨C,_,hc⟩ := estimate hν hV hm
  have ht := (hs.const_mul C).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  exact (tests hν 64 hw).measured hν hS hp
    (squeeze_zero' (.of_forall fun _ => Trace.Band.heat_nonneg _) hc ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
end
