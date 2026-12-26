module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly.Plan
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Target.Test
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Small
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment.Result

/-! Choose the truncation and a complete replica trial at every sufficiently small twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly

open MeasureTheory Filter
open Outer (Table)
open Schedule (size level width cutoff factor copies)
open Exchange (Cost)
open Closure (p slack power)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {P : Table N V E} {D F C CL t : ℝ} {d : V → ℝ}


open Passage (Trial)
def epsilon := slack / (4*p)

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon,Closure.slack,Closure.p,Closure.q]

def Tested (D CL : ℝ) : Prop :=
  ∀ {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (P : Table N V E) {d : V → ℝ} {t : ℝ} (l : ℕ),
    Network P.u P.v P.J D → Split.Box d → 0 < t →
    let y := fun e => 2^l * P.s e
    let M := P.angular (Prism.raised P.s l) d
    Passage.logTest P.u P.v P.J y d (CL - Real.log t) ≤ M + t * Fintype.card V ∧
    Passage.logTest P.u P.v P.J (fun e => 2*y e) d (CL - Real.log t) ≤ M + t * Fintype.card V

theorem tested (D : ℝ) : ∃ CL, 1 ≤ CL ∧ Tested D CL := by
  obtain ⟨C,_,hh⟩ := Target.tests D
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro N V E _ _ _ P d t l hn hd ht
  exact hh P l hn hd ht (sub_le_sub (le_max_right _ _) le_rfl)

def Valid (D F CL C t : ℝ) : Prop :=
  ∀ {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (P : Table N V E) {d : V → ℝ} (l : ℕ), Network P.u P.v P.J D → Split.Box d →
      (∀ e, |P.s e| ≤ t) →
      ∃ π, Trial P.u P.v P.J P.s d D t (width t) (cutoff t) (Expense.amount P F D t d) π
        (fun e => 2^l * P.s e) CL (CL - Real.log t) (level t) (P.angular (Prism.raised P.s l) d)
        (copies t) (2*level t) C epsilon

theorem valid (hCL : 1 ≤ CL) (hC : 0 < C) (hf : Prepared D F) (he : Tested D CL)
    (hp : Passage.Prediction D CL C) : ∀ᶠ t in 𝓝[>] (0:ℝ), Valid D F CL C t := by
  filter_upwards [Schedule.small D C hC epsilon_pos] with t ht
  obtain ⟨ht,hu,hK,ha,hr,h₁,h₂⟩ := ht
  have ht' : t ≤ 1 := by linarith
  intro N V E _ _ _ P d l hn hd hs
  obtain ⟨π,hπ⟩ := hf P hn hd ht hu hs hK
  obtain ⟨ht₁,ht₂⟩ := he P l hn hd ht
  have hk := Schedule.level_one t
  have hl := Schedule.level_ge t
  have hL : CL - Real.log t ≤ CL * (1+(level t:ℝ)) := by
    linarith only [hl,neg_le_abs (Real.log t),abs_nonneg (Real.log t),
      mul_le_mul_of_nonneg_right hCL (Nat.cast_nonneg (α := ℝ) (level t))]
  have hm := P.angular_nonneg (Prism.raised P.s l) hd
  have hx := (Schedule.noise_small ht ht').trans (show t^2 ≤ t by
    rw [sq]; exact mul_le_of_le_one_right ht.le ht')
  have hl' : Schedule.noise (2*level t) ≤ t^2 := (Schedule.noise_end ht).trans
    (pow_le_pow_of_le_one ht.le ht' (by decide))
  exact ⟨π,hπ,fun _ hs' => ⟨hπ,hs',hk,hx,sub_nonneg.mpr
    ((Real.log_nonpos ht.le ht').trans (zero_le_one.trans hCL)),hL,Schedule.copies_pos ht,
    ha,hm,ht₁,ht₂⟩,hp,hC,hCL,epsilon_pos,h₁,h₂,hr,hl'⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly
end
