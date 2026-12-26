module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Pick
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Reply
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Operator

/-! Summing the live endpoints gives exactly the mass in the independent endpoint
space. For orders below the shape cutoff the only costs are the factorial and the radius.
See onset/jump.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {K m J d : ℕ} {site : Fin K → V}
  {j : Fin K} {I : Option (Set V)} {Λ : Scale V}

omit [Fintype V] in
theorem live_mass (x : Fin d → V) :
    ∑ e : Fin (K+1), (if j.val < e.val then mass site m x e else 0) = alive site m x (j.val+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun e => if j.val < e then mass site m x e else 0) (K+1),
    ← sum_filter,← sum_mass x (by omega)]
  refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp only [mem_filter,mem_range,mem_Ico]
  omega

/-- The low kernel's norm in the independent endpoint space. -/
theorem tagged_sq (U : (Fin d → V) → ℝ) :
    norm 2 (Insert.oneRow (Lift.tagged site m j I U)) ^ 2 = lowMass site m j I U := by
  let F : Entry V × ℕ → ℝ := fun p => if h : p.1.1 = d then
    if j.val < p.2 ∧ Marked I p.1.2 then U (p.1.2 ∘ Fin.cast h.symm) ^ 2 else 0 else 0
  rw [norm_two_sq,lowMass,Fintype.sum_unique]
  refine Eq.trans ?_ ((Lift.sum_labels site m d F).trans ?_)
  · refine sum_congr rfl fun z _ => ?_
    by_cases hm : Marked I (Lift.sites z) <;> by_cases ht : j.val < Lift.stop z <;>
      simp [F,Insert.oneRow,Lift.tagged,Lift.kernel,Lift.label,Lift.liveWeight,hm,ht,mul_pow]
  · refine sum_congr rfl fun x _ => ?_
    by_cases hm : Marked I x
    · rw [ite_eq_left hm,← live_mass, sum_mul]
      refine sum_congr rfl fun e _ => ?_
      by_cases ht : j.val < e.val <;> simp [F,ht,hm]
    · simp [F,hm]

omit [Fintype V] [DecidableEq V] in
theorem square_small (h : d < Λ.L) (x : Fin d → V) :
    square Λ.A Λ.L Λ.T Λ.height Λ.v x = 1 / ((d.factorial:ℝ) * (Λ.v^d)^2) := by
  have hc : Shape.cost Λ.A Λ.L Λ.T (Λ.height ∘ x) = 0 := by
    refine sum_eq_zero fun t _ => ?_
    have ha : Shape.above (Λ.height ∘ x) t ≤ d :=
      (card_le_univ _).trans_eq (Fintype.card_fin d)
    rw [Shape.load,Icc_eq_empty (by omega),sum_empty,ite_self]
  rw [square,Shape.weight,hc,zero_div,neg_zero,Real.exp_zero,← pow_mul,mul_comm d]

/-- The live endpoint weight on the original table. -/
def present (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (j : Fin K) (I : Option (Set V))
    (a : Cell J K V) : ℝ :=
  if j.val < Report.final a then labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I a else 0

omit [Fintype V] in
theorem present_sq (h : d < Λ.L) (hJ : d ≤ J) (x : Fin d → V) :
    ∑ e : Fin (K+1), present site m J Λ j I ⟨⟨d,Nat.lt_succ_of_le hJ⟩,(x,e)⟩^2 =
      (if Marked I x then alive site m x (j.val+1) else 0) /
        ((d.factorial:ℝ) * (Λ.v^d)^2) := by
  rw [← live_mass]
  by_cases hm : Marked I x
  · rw [ite_eq_left hm,sum_div]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : j.val < e.val
    · simp only [present,Report.final,he,ite_true,labelWeight,hm,coef_sq Λ.v_pos,square_small h]
      ring
    · simp [present,Report.final,he]
  · simp [present,labelWeight,hm]

theorem lowMass_le (h : d < Λ.L) (hJ : d ≤ J) (f : Entry V → ℝ) :
    lowMass site m j I (fun x : Fin d → V => f ⟨d,x⟩) ≤
      ((d.factorial:ℝ) * (Λ.v^d)^2) * ∑ a, (present site m J Λ j I a * f (Report.table a))^2 := by
  have hd : 0 < (d.factorial:ℝ) * (Λ.v^d)^2 :=
    mul_pos (by positivity) (pow_pos (pow_pos Λ.v_pos _) _)
  rw [← div_le_iff₀' hd,lowMass,sum_div,Fintype.sum_sigma]
  refine le_trans ?_ (single_le_sum (f := fun i : Fin (J+1) => ∑ p,
    (present site m J Λ j I ⟨i,p⟩ * f (Report.table ⟨i,p⟩))^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ ⟨d,Nat.lt_succ_of_le hJ⟩))
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => le_of_eq ?_
  simp only [Report.table,mul_pow,← sum_mul]
  rw [present_sq h hJ x]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
