module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Status
import Mathlib.Tactic.Ring

/-! For a prescribed first mark, the remaining
factor is twice the local threshold until that report is visited.
When the visit gives the wrong mark the factor vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function
open scoped Classical

variable {T : Type} {s : State T} {i : T} {θ : ℝ} {W : State T → ℝ}

def due (θ : ℝ) : Status → ℝ
  | .fresh => 2*θ
  | .first => 1
  | .agree => 0
  | .second => 0
  | .hit => 0

def single (A : Finset T) (θ : ℝ) (s : State T) := ∏ i ∈ A, due θ (s i)

variable {A : Finset T}

theorem single_nonneg (hθ : 0 ≤ θ) (A : Finset T) (s : State T) :
    0 ≤ single A θ s := by
  apply prod_nonneg
  intro i _
  cases s i <;> simp [due,hθ]

theorem single_start (A : Finset T) (θ : ℝ) :
    single A θ (start T) = (2*θ)^A.card := by
  simp [single,start,due]

theorem single_paid (h : ∀ i ∈ A, s i = .first) :
    single A θ s = 1 :=
  prod_eq_one fun i hi => by rw [h i hi]; rfl

theorem single_update (ha : i ∈ A) (m : Status) :
    single A θ (update s i m) = due θ m * single (A.erase i) θ s := by
  unfold single
  rw [← mul_prod_erase _ _ ha, update_self]
  apply congrArg (due θ m * ·)
  exact prod_congr rfl fun _ h => by rw [update_of_ne (mem_erase.mp h).1]

theorem single_skip (ha : i ∉ A) (m : Status) :
    single A θ (update s i m) = single A θ s :=
  prod_congr rfl fun _ h => by rw [update_of_ne (ne_of_mem_of_not_mem h ha)]

theorem single_same (A : Finset T) (s : State T) (i : T) :
    single A θ (update s i .hit) = single A θ (update s i .second) := by
  by_cases ha : i ∈ A
  · rw [single_update ha,single_update ha]
    rfl
  rw [single_skip ha,single_skip ha]

theorem single_less (hθ : 0 ≤ θ) (A : Finset T) (s : State T) (i : T) :
    single A θ (update s i .second) ≤ single A θ s := by
  by_cases ha : i ∈ A
  · rw [single_update ha,due,zero_mul]
    exact single_nonneg hθ A s
  rw [single_skip ha]

theorem single_control (hθ : 0 ≤ θ) (A : Finset T) : Control θ (single A θ) := by
  refine ⟨single_nonneg hθ A,?_,?_,?_,?_⟩
  · intro s i _
    by_cases ha : i ∈ A
    · rw [single_update ha,single_update ha,due,due,zero_mul,one_mul]
      exact single_nonneg hθ _ _
    rw [single_skip ha,single_skip ha]
  · intro s i hi
    by_cases ha : i ∈ A
    · have he : single A θ s = 2*θ * single (A.erase i) θ s := by
        rw [single,← mul_prod_erase _ _ ha,hi,due]
        rfl
      rw [single_update ha,single_update ha,due,due,he]
      exact le_of_eq (by ring)
    rw [single_skip ha,single_skip ha,sub_self,zero_mul,add_zero]
  · exact fun s i _ => (single_same A s i).le
  intro s i _
  rw [single_same,sub_self,zero_mul,sub_zero]
  exact single_less hθ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
