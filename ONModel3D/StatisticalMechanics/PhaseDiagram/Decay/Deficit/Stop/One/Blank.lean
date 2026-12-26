module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Price

/-! A weighted reading of a general pair form at the blank second entry. This gives the
algebra for charging the pure additional-signal correction on the observed column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V : Type} {K m J : ℕ}
  {site : Fin K → V} {Λ : Scale V} {I : Option (Set V)} {τ : Record K → ℕ}

def blank (F : Pair.Form V) (x : Entry V) (_ : Unit) := Pair.value F x (Walk.blank V)

theorem blank_natural {F : Pair.Form V} (h : Pair.Natural F) : Lift.Symmetric (blank F) :=
  fun r π y _ => h.perm r π y _

theorem blank_right (D F : Pair.Form V) (d : ℕ) [NeZero d] :
    blank (Pair.piece false d D * F) = 0 := by
  funext x c
  exact (Pair.right_single d D F x (Walk.blank V)).trans
    (Pair.single_short _ _ _ _ (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem blank_adds {D F : Pair.Form V} (hD : Pair.Natural D) (hF : Pair.Natural F) (d : ℕ) :
    Lift.Adds (Pair.atom d D) (blank F) (blank (Pair.piece true d D * F)) := by
  unfold blank
  simpa only [one_mul,Pair.single] using
    Lift.adds_single hD hF d (fun _ : Unit => Walk.blank V) fun _ => 1

open Joint (Mark)

variable {s w : ℝ} {R : ℕ} {Λ' : Scale ↥(slab s w R)}
  {site' : Fin K → ↥(slab s w R)} {a : Mark R → ℝ} {k : Fin K}

def price (site : Fin K → ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (k : Fin K) (a : Mark R → ℝ) (F : Pair.Form ↥(slab s w R)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ U : Mark R, norm 4 (Lift.cellRows site m J Λ (U.label s w) k (blank F)) ≤ c * a U

theorem price_rule (ha : ∀ U, 0 ≤ a U) {u : ℝ} (hu : 0 ≤ u)
    (D : Pair.Form ↥(slab s w R))
    (h : ∀ (d : ℕ) [NeZero d], d ≤ 3 → ∀ (F : Pair.Form ↥(slab s w R)) (c : ℝ),
      Pair.Natural F → price site' m J Λ' k a F c →
      price site' m J Λ' k a (Pair.piece true d D * F) (u*c)) :
    Pair.Price (price site' m J Λ' k a) D J u where
  zero := by
    refine ⟨le_rfl,fun U => ?_⟩
    have hz : Lift.cellRows site' m J Λ' (U.label s w) k (blank 0) = 0 := by
      ext x b
      simp [Lift.cellRows,blank,Pair.value]
    rw [hz,Schatten.norm_zero (by norm_num),zero_mul]
  mono := fun {F c c'} hf he => ⟨hf.1.trans he,fun U =>
    (hf.2 U).trans (mul_le_mul_of_nonneg_right he (ha U))⟩
  add := by
    intro F G c c' hf hg
    refine ⟨add_nonneg hf.1 hg.1,fun U => ?_⟩
    rw [add_mul]
    refine le_trans ?_ (add_le_add (hf.2 U) (hg.2 U))
    refine le_trans (le_of_eq ?_) (Schatten.norm_add_le (by norm_num) _ _)
    congr 1
    ext x b
    simp only [Lift.cellRows,of_apply,blank,Pair.value,Matrix.add_apply,Pi.add_apply,
      Table.Partition.Series.add_apply,mul_add]
    split_ifs <;> simp
  sub := by
    intro F G c c' hf hg
    refine ⟨add_nonneg hf.1 hg.1,fun U => ?_⟩
    rw [add_mul]
    refine le_trans ?_ (add_le_add (hf.2 U) (hg.2 U))
    refine le_trans (le_of_eq ?_) (Schatten.norm_sub_le (by norm_num) _ _)
    congr 1
    ext x b
    simp only [Lift.cellRows,of_apply,blank,Pair.value,Matrix.sub_apply,Pi.sub_apply,
      Table.Partition.Series.sub_apply,mul_sub]
    split_ifs <;> simp
  scale := by
    intro t F c hf
    refine ⟨mul_nonneg (abs_nonneg _) hf.1,fun U => ?_⟩
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.2 U) (abs_nonneg _))
    rw [← Schatten.norm_smul (p := 4) (by norm_num)]
    refine le_of_eq (congrArg (norm 4) ?_)
    ext x b
    simp only [Lift.cellRows,of_apply,blank,Pair.value_scalar,Matrix.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  insert := by
    intro b d _ hd F c hF hf
    cases b
    · refine ⟨mul_nonneg hu hf.1,fun U => ?_⟩
      have hz : Lift.cellRows site' m J Λ' (U.label s w) k (blank (Pair.piece false d D * F)) = 0 := by
        rw [blank_right]
        ext x i
        simp [Lift.cellRows]
      rw [hz,Schatten.norm_zero (by norm_num)]
      exact mul_nonneg (mul_nonneg hu hf.1) (ha U)
    · exact h d hd F c hF hf
  congr := by
    intro F G c hf he
    refine ⟨hf.1,fun U => le_trans (le_of_eq ?_) (hf.2 U)⟩
    refine congrArg (norm 4) ?_
    ext x b
    simp only [Lift.cellRows,of_apply,blank]
    rw [he (Report.table x) (Walk.blank _) (Nat.le_of_lt_succ x.1.isLt) (Nat.zero_le _)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
