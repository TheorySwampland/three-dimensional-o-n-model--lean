module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Path
import Mathlib.Tactic

/-! Each innovation is independent of the whole part of the path already
observed in the selected order. At the first reverse residual the variance may vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}

def impulse (j l : Fin m) : ℝ := if l = j then 1 else 0

theorem row_impulse (j : Fin m) :
    row (ι := ι) (impulse j) = fun W => W j := by
  ext W i
  simp [row,impulse]

theorem impulse_inner (j : Fin m) {k : ℕ} (hk : k ≤ j.val) :
    (∑ l, before k l * impulse j l) = 0 := by
  simp [impulse,before,not_lt.mpr hk]

theorem watch_row (rev : Bool) (j : Fin m) :
    watch (ι := ι) rev j = fun W e => row (before (clock rev j e.1).val) W e.2 := by
  simp only [row_before]
  rfl

variable [Fintype ι] [DecidableEq ι]

theorem innovation_preserving (hΔ : 0 < Δ) (rev : Bool) (j : Fin m) :
    MeasurePreserving (innovation rev j) (law m ι Δ) (step ι (scale rev j Δ)) := by
  cases rev
  · exact increment_preserving _ _
  exact ⟨(continuous_residual j).measurable,map_residual hΔ j⟩

theorem innovation_indep (hΔ : 0 < Δ) (rev : Bool) (j : Fin m) :
    IndepFun (watch rev j) (innovation rev j) (law m ι Δ) := by
  let p (e : Fin (m+1) × ι) : Fin m → ℝ := before (clock rev j e.1).val
  rw [watch_row]
  cases rev
  · have ho (e : Fin (m+1) × ι) : (∑ l, p e l * impulse j l) = 0 :=
      impulse_inner j (show (clock false j e.1).val ≤ j.val by simp [clock])
    have h := indep_row hΔ p Prod.snd (impulse j) ho
    rw [row_impulse] at h
    exact h
  have ho (e : Fin (m+1) × ι) : (∑ l, p e l * bridge j l) = 0 :=
    bridge_inner j (show j.val+1 ≤ (clock true j e.1).val by simp [clock])
  have h := indep_row hΔ p Prod.snd (bridge j) ho
  rw [row_bridge] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
