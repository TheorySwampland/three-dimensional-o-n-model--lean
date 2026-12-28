module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration

/-! Marginal of the root word and a full terminal box. After
regrouping, the original spin law is used only for the joint masses
of the initial letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory ProbabilityTheory
open UniqueCFT.Report (Law)
open Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2

variable {A H U : Type} [Fintype A] [Fintype H]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {c : Site} {L r k m n N : ℕ} (P : Tree A H c L)
    (x : Word H m → U) (ν : ProbabilityMeasure Ω)

theorem full (hm : m ≤ n) (hn : n ≤ N) (y : Word A n) (u : U) (v : Word A N) :
    (P.sample (outer n N) x (glue n N) ν).real {(y,u,v)} =
      ({y} : Set (Word A n)).indicator 1 (extract hn v) *
        ∑ h, P.history.mass ν h * (P.step h).mass v *
          ({u} : Set U).indicator 1 (x (extract (hm.trans hn) h)) := by
  rw [← Set.singleton_prod_singleton,← Set.singleton_prod_singleton,
    P.event _ _ _ ν y (by measurability)]
  have hi (h : Word H N) (_ : h ∈ Finset.univ) :
      Integrable (fun σ => P.history.weight h σ * (P.step h).mass v *
        ({u} : Set U).indicator 1 (x (extract (hm.trans hn) h))) ν.toMeasure :=
    (((P.history.weight_test h).integrable _).mul_const _).mul_const _
  have he : (∑ h, P.history.mass ν h * (P.step h).mass v *
        ({u} : Set U).indicator 1 (x (extract (hm.trans hn) h))) =
      ∫ σ, ∑ h, P.history.weight h σ * (P.step h).mass v *
        ({u} : Set U).indicator 1 (x (extract (hm.trans hn) h)) ∂ν.toMeasure := by
    rw [integral_finsetSum _ hi]
    simp only [integral_mul_const,Sensor.mass]
  rw [he,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Kernel.prod_apply,measureReal_prod_prod,P.right_glue hn,← P.left_mass x (hm.trans hn)]
  by_cases hy : extract hn v = y
  · subst y
    rw [P.left_extract x hm hn]
    simp only [Set.indicator_of_mem (Set.mem_singleton _),Pi.one_apply,one_mul]
    rw [mul_comm _ (panel P.output _ _ |>.mass _),← mul_assoc,
      mul_comm (P.output.weight _ _),split_weight]
  · simp [hy]

def transition (K : Site → Word H r → Law A) (w : Word H (combine N r)) :
    Law (Word A N) :=
  Law.array fun i => K i.val (group H N r w i)

theorem initial (hm : m ≤ n) (hn : n ≤ N) (hk : k ≤ combine m r) : k ≤ combine N r :=
  hk.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hm.trans hn)) _)

theorem initial_mass (Q : Sensor H c L) (K : Site → Word H r → Law A)
    (hm : m ≤ n) (hn : n ≤ N) (hk : k ≤ combine m r)
    (y : Word A n) (u : Word H k) (v : Word A N) :
    ((one Q r K).sample (outer n N) (root hk) (glue n N) ν).real {(y,u,v)} =
      ({y} : Set (Word A n)).indicator 1 (extract hn v) *
        ∑ w, Q.mass ν w * (transition K w).mass v *
          ({u} : Set (Word H k)).indicator 1 (extract (initial hm hn hk) w) := by
  rw [full _ _ _ hm hn]
  congr 1
  refine (Fintype.sum_equiv (group H N r) _ _ fun w => ?_).symm
  have he : Q.mass ν w = (grouped Q r).mass ν (group H N r w) := by
    simp only [Sensor.mass,grouped_mass]
  rw [he,root_group]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
