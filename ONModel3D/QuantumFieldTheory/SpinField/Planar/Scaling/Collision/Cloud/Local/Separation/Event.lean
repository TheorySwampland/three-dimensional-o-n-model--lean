module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Local.Definition

/-! Pairwise control of the probability of close approaches. The first
window is averaged together with each later window, so either window
may be concentrated at an atom. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)

variable {n : ℕ} {ρ δ : ℝ} {w : Dose} {L : List Dose}

private theorem sum_pair (hw : Prob w) {f g h : Site → ℝ}
    (he : ∀ x, f x ≤ g x + h x) : sum w f ≤ sum w g + sum w h := by
  unfold sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (he x) (hw.1 x)

private theorem sum_le_add (hw : Prob w) {f g : Site → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ g x + c) : sum w f ≤ sum w g + c := by
  have he := hw.2
  simp only [sum,mul_one] at he
  refine (Finset.sum_le_sum (s := w.support) (fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (hw.1 x))).trans_eq ?_
  simp only [sum,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,he,one_mul]

private def miss (n : ℕ) (ρ : ℝ) (x : Site) (p : List Site) : ℝ :=
  if ∀ y ∈ p, ρ ≤ dist (point n x) (point n y) then 0 else 1

private theorem miss_bound (hw : Prob w) (hL : Probability L)
    (h : ∀ v ∈ L, near n ρ w v ≤ δ) :
    sum w (fun x => sample L (miss n ρ x)) ≤ L.length * δ := by
  induction L with
  | nil => simp [sample,miss,sum]
  | cons v L ih =>
    have hv := hL v List.mem_cons_self
    have ht := ih hL.tail (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine le_trans ?_ (add_le_add (h v List.mem_cons_self) ht)
    unfold near
    refine sum_pair hw fun x => ?_
    rw [sample]
    refine sum_le_add hv fun y => ?_
    let d : ℝ := if ρ ≤ dist (point n x) (point n y) then 0 else 1
    have he (p : List Site) : miss n ρ x (y :: p) ≤ d + miss n ρ x p := by
      simp only [miss,d,List.forall_mem_cons]
      split_ifs <;> norm_num
      tauto
    exact (sample_mono hL.tail.pos (fun p _ => he p)).trans_eq (by
      rw [sample_add,sample_const hL.tail])

/-- Independent draws fail the minimum-distance condition with
probability at most the squared length times the worst pair risk. -/
theorem separation_near (hL : Probability L) (hδ : 0 ≤ δ)
    (h : L.Pairwise (fun w v => near n ρ w v ≤ δ)) :
    sample L (fun p => if p.Pairwise (fun i j => ρ ≤ dist (point n i) (point n j))
      then 0 else 1) ≤ (L.length : ℝ)^2 * δ := by
  let bad (p : List Site) : ℝ :=
    if p.Pairwise (fun i j => ρ ≤ dist (point n i) (point n j)) then 0 else 1
  change sample L bad ≤ _
  induction L with
  | nil => simp [sample,bad]
  | cons w L ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    have hw := hL w List.mem_cons_self
    have ht := ih hL.tail h₂
    have hb := miss_bound hw hL.tail h₁
    rw [sample]
    refine le_trans (sum_le_add hw (g := fun x => sample L (miss n ρ x))
      (c := sample L bad) ?_) ?_
    · intro x
      rw [← sample_add]
      refine sample_mono hL.tail.pos fun p _ => ?_
      simp only [bad,miss,List.pairwise_cons]
      split_ifs <;> norm_num
      tauto
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hb,ht,hδ,mul_nonneg (Nat.cast_nonneg L.length) hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
