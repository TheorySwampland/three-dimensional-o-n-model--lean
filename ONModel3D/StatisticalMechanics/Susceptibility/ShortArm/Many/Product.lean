module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Many.Single
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack.Result
import Mathlib.Tactic

/-! Retain the complete outer record while removing one successful
test at a time. The other tests only read bonds outside the current
cube, since the selected cubes are pairwise disjoint. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Many

open ExternalField
open ShortArm.Flag (Bond bonds)
open Cut (cube outer Factor mass)
open Pack (localArm trials Apart)
open Score (record)

variable {N : ℕ+} {β h p : ℝ} {a j : Fin N} {n r : ℕ}
  {Λ : Finset Site} {w : Profile N} {ψ : Pattern N Λ → ℝ}
  {z : Site} {D : Finset Bond} {X : Finset Site}

private theorem observe (hi : box r ⊆ Λ) (hz : cube z n ⊆ box r)
    (hx : ∀ x ∈ X, cube x n ⊆ box r)
    (hd : ∀ x ∈ X, Disjoint (cube x n) (cube z n)) (A : Finset Bond) :
    let G := fun T => record (outer Λ (box r)) D T * trials n X T
    G (A ∩ outer Λ (cube z n)) = G A := by
  have hb : outer Λ (box r) ⊆ outer Λ (cube z n) :=
    Flag.bonds_mono (Finset.sdiff_subset_sdiff (by exact Finset.Subset.rfl) hz)
  dsimp only
  rw [record,record,Finset.inter_assoc,Finset.inter_eq_right.mpr hb]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun x hm => ?_)
  have hx' : bonds (cube x n) ⊆ outer Λ (cube z n) :=
    Flag.bonds_mono (fun _ he => Finset.mem_sdiff.mpr
      ⟨hi (hx x hm he),Finset.disjoint_left.mp (hd x hm) he⟩)
  rw [localArm,Finset.inter_assoc,Finset.inter_eq_right.mpr hx']
  rfl

theorem product (hf : Cut.Free β a j h) (hs : Small β a j h n p) (hp : 0 ≤ p)
    (hi : box r ⊆ Λ) (hw : ∀ x, w x a = 0) (hinner : ∀ x ∈ box r, w x = axial j h x)
    (hψ : Factor a (box r) ψ) (hD : D ⊆ outer Λ (box r))
    (hx : ∀ x ∈ X, cube x n ⊆ box r) (hd : Apart n X) :
    score β a Λ w ψ (fun A => record (outer Λ (box r)) D A * trials n X A) ≤
      p^X.card * mass β a Λ w (outer Λ (box r)) D ψ := by
  induction X using Finset.induction_on with
  | empty =>
    simpa only [trials,Finset.prod_empty,mul_one,Finset.card_empty,pow_zero,one_mul] using
      (Score.selected (β := β) (w := w) hψ.cont (Score.outer_sub ..) hD).le
  | @insert z X hz ih =>
    have hz' := hx z (Finset.mem_insert_self ..)
    have hx' x (hm : x ∈ X) := hx x (Finset.mem_insert_of_mem hm)
    have hd' : Apart n X := fun _ hu _ hv =>
      hd _ (Finset.mem_insert_of_mem hu) _ (Finset.mem_insert_of_mem hv)
    have he x (hm : x ∈ X) : Disjoint (cube x n) (cube z n) :=
      hd x (Finset.mem_insert_of_mem hm) z (Finset.mem_insert_self ..)
        (fun hxz => hz (hxz ▸ hm))
    let G := fun A => record (outer Λ (box r)) D A * trials n X A
    have hg (A) : 0 ≤ G A :=
      mul_nonneg (by unfold record; split <;> norm_num) (Pack.trials_nonneg ..)
    have hψ' : Factor a (cube z n) ψ :=
      ⟨hψ.cont,hψ.pos,hψ.blind,fun σ τ heq =>
        hψ.away σ τ fun x h => heq x fun hm => h (hz' hm)⟩
    have hl := single hf hs (hz'.trans hi) hw (fun x hm => hinner x (hz' hm)) hψ'
      hg (observe hi hz' hx' he)
    have heq (A) : record (outer Λ (box r)) D A * trials n (insert z X) A =
        G A * localArm n z A := by
      unfold G trials
      rw [Finset.prod_insert hz]
      ring
    simp_rw [heq,Finset.card_insert_of_notMem hz,pow_succ',mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left (ih hx' hd') hp)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Many
