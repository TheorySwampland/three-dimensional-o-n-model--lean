module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Capacity

/-! At its chosen layer a separated label becomes a single reading again,
with a smaller Lipschitz constant and moment scale. See slow/fine.md (6)–(7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Cumulant.Model
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {β C : ℝ} {P : Param} {d l : ℕ} {v : Site} {ι : Type}

/-- The reading after joining the two choices of a signed displacement. -/
def joined (i j : Fin N) (P : Param) (l : ℕ) (x v : Site) : SpinConfiguration N → ℝ :=
  avg Model.move (diff v (kernel P.K P.M l)) (amp i j x)

theorem joined_eq (x : Site) (σ : SpinConfiguration N) :
    joined i j P l x v σ =
      avg Model.move (kernel P.K P.M l) (amp i j (x+v)) σ -
        avg Model.move (kernel P.K P.M l) (amp i j x) σ :=
  congrFun (avg_diff_amp i j x) σ

/-- The single reading can be used at every subsequent layer without a shift. -/
theorem joined_entry (I : Input β i j ν C P) (hP : P.Fits) (hs : IsSpinSymmetric ν)
    (hm : ∀ z, MeasurePreserving (Model.move z) ν.toMeasure ν.toMeasure)
    (x : ι → Site) (E : Set Site) (Z : SpinConfiguration N → ℝ)
    (hl : 1 ≤ l) (hl' : l ≤ P.J) (hd : 1 ≤ d) (hds : d ≤ P.M ^ l)
    (hv : ∀ c, Even (v c) ∧ |v c| ≤ (d:ℤ)) (y : Site) :
    (tower P i j ν hm x E Z).Entry l 0 0 l y (fee P.K (P.M ^ l) d) 1 (.single 0 1)
      (fun _ : Unit => joined i j P l y v) := by
  have hθ := (kernel_properties hP.K hP.order hl).2
  have hv' (c : Fin 3) : |v c| ≤ ((P.M ^ l : ℕ):ℤ) :=
    (hv c).2.trans (by exact_mod_cast hds)
  let S := tower P i j ν hm x E Z
  have hF : S.model.Lip 1 (amp i j y) := amp_lip _
  have hL := S.model.lip_avg hF zero_le_one (diff_mass_fee hθ hv hds)
  rw [mul_one] at hL
  have hH : Measurable[S.model.field (ball y 0)] (amp i j y) :=
    amp_home fun c => by simp
  have hH' := S.model.avg_home (r' := (3 * 1 - 0) * S.radius l) hH (diff_support hθ hv')
    (by change 0 + 2 * P.M ^ l ≤ (3 * 1 - 0) * P.M ^ l; omega)
  refine ⟨le_rfl, fee_pos hP.K (hd.trans hds) hd, fun _ => hL, fun _ => ?_, .inl rfl,
    fun _ => ?_, le_rfl, fun _ => hH', fun _ => ?_⟩
  · rw [joined, mean_avg (lip_tame (amp_lip y)) hm, amp_mean hs, mul_zero]
  · rw [avg_single]
    exact diff_moment I.setting hs hm hθ hP.K (hd.trans hds) hds hv (I.spread l hl hl')
      I.spread_nonneg (hP.size_pos _).le (zero_le_one.trans hP.one) I.norm y
  · rw [avg_single]
    exact hH'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
