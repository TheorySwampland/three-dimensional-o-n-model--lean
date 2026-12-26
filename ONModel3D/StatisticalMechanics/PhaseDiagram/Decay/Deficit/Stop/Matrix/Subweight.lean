module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Delete

/-! The endpoint and the mark in a low insertion on the selected rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

/-- Selection of a single degree and mirror. -/
def family (S : Finset Site) (A : ℝ) (R : ℕ) (p : ℤ) (r : ℕ) : Set (Entry ↥S) :=
  {x | x.1 = r ∧ Group A R p x.2}

theorem split_alive {V : Type} [DecidableEq V] (site : Fin K → V) (m k : ℕ) (S : Pick d u)
    (x : Fin (d+u) → V) :
    alive site m x k ≤ alive site m (S.split x).1 k := by
  have h : alive site m x k = alive site m (S.split x).1 k * alive site m (S.split x).2 k := by
    rw [alive,← Equiv.prod_comp S.equiv,Fintype.prod_sum_type]
    rfl
  rw [h]
  exact mul_le_of_le_one_right (alive_nonneg _ _) (Slice.alive_le _ _ _)

theorem fresh [NeZero d] {V : Type} (I : Option (Set V)) (S : Pick d u)
    (x : Fin (d+u) → V) (h : Marked I x) : Marked (Lift.tag I (removed S)) (S.split x).1 := by
  by_cases hs : Pick.origin d u ∈ S.val
  · simp only [Lift.tag,removed,decide_eq_true_eq,ite_eq_left hs]
    exact (Lift.marked_fresh S hs x I).mpr h
  · simp [Lift.tag,removed,hs,Marked]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Board μ s w R K J}
  {t : ℤ} {z : ℝ} {I : Mark R}

theorem norm_restrict (P : Board μ s w R K J) (I : Mark R)
    (D : Set (Entry ↥(slab s w R))) (t : ℕ) (k : Fin K) (q : Fin (J+1))
    (x : Fin q → ↥(slab s w R)) :
    (∑ e : Fin (K+1) with k.val < e.val, P.restrict I D t ⟨q,x,e⟩^2) ≤
      if (⟨q,x⟩ : Entry ↥(slab s w R)) ∈ D ∧ Marked (I.label s w) x then
        square P.Λ.A P.Λ.L P.Λ.T P.Λ.height P.Λ.v x * alive P.site P.m x (k.val+1) else 0 := by
  have h := Deficit.One.sum_weight P.site P.m J P.Λ (I.label s w) D
    (fun _ => 1) k.isLt q x
  simp only [one_pow,mul_one] at h
  rw [← h,sum_filter]
  refine sum_le_sum fun e _ => ?_
  by_cases he : k.val < e.val
  · rw [ite_eq_left he]
    unfold Board.restrict
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact False.elim (h₂ ⟨h₁.1,he⟩)
    all_goals rw [zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [ite_eq_right he]
    split_ifs <;> positivity

theorem subweight_pick [NeZero d] (hR : P.Λ.T = R) (hh : ∀ x, P.Λ.height x = (x.val 0).toNat)
    (hv : P.Λ.v ≤ 1) (hw : w ≤ 1) (hi : Within (I.label s w) t z R)
    (q : ℕ) (k : Fin K) (S : Pick d u) (hr : d+u ≤ J) (p : ℤ) :
    Subweight P.site P.m P.Λ.v k (I.label s w)
      (P.restrict I (family _ P.Λ.A R p (d+u)) q) S hr
      (fun y => subweight P.Λ.A P.Λ.L R P.Λ.v p (Pick.origin d u)
        (band _ t z R) S.valᶜ (retain S y)) := by
  intro x y
  let a := S.split.symm (x,y)
  have ha : S.split a = (x,y) := S.split.apply_symm_apply _
  refine (norm_restrict P I _ q k ⟨_,Nat.lt_succ_of_le hr⟩ a).trans ?_
  split_ifs with hm ht
  · have hg : Group P.Λ.A R p a := hm.1.2
    have hx : Marked (I.label s w) a := hm.2
    have he : a (Pick.origin d u) ∈ band _ t z R :=
      within_first hw (by have := NeZero.pos d; omega) hi hx
    have hs := subweight_sq (L := P.Λ.L) P.Λ.v_pos S hg he
    rw [ha] at hs
    have h₁ := split_alive P.site P.m (k.val+1) S a
    rw [ha] at h₁
    have h₂ : 1 ≤ ((P.Λ.v ^ d)⁻¹)^2 := by
      refine one_le_pow₀ (one_le_inv₀ (pow_pos P.Λ.v_pos _ ) |>.mpr ?_)
      exact pow_le_one₀ P.Λ.v_pos.le hv
    rw [hR,show P.Λ.height = fun x => (x.val 0).toNat from funext hh]
    exact mul_le_mul (hs.trans (le_mul_of_one_le_left (sq_nonneg _) h₂)) h₁
      (alive_nonneg _ _) (by positivity)
  · have ht' := fresh (I.label s w) S a hm.2
    rw [ha] at ht'
    exact False.elim (ht ht')
  · exact mul_nonneg (by positivity) (alive_nonneg _ _)
  · simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
