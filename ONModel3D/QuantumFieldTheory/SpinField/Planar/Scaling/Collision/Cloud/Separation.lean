module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Separation.Head

/-! A union bound for the failure of pairwise separation. Uniform
estimates on separated samples then pass to the weighted average with
an error controlled by the cost of the exceptional event. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

variable {I : Type} {L : List (I →₀ ℝ)}

private theorem sample_tail_first (w : I →₀ ℝ) (L : List (I →₀ ℝ)) (f : List I → ℝ) :
    sample (w :: L) f = sample L (fun p => sum w (fun x => f (x :: p))) := by
  rw [sample]
  unfold sum
  rw [sample_sum L w.support (fun x p => w x * f (x :: p))]
  exact Finset.sum_congr rfl fun x _ => (sample_const_mul L (w x) (fun p => f (x :: p))).symm

variable (R : I → I → Prop) [DecidableRel R] {δ : ℝ}

/-- No symmetry of the relation is needed. The first sampled site is
tested against each of the fixed later sites in their given order. -/
theorem separation (hL : Probability L) (hδ : 0 ≤ δ)
    (h : ∀ w ∈ L, ∀ y, sum w (fun x => if R x y then 0 else 1) ≤ δ) :
    sample L (fun p => if p.Pairwise R then 0 else 1) ≤ (L.length : ℝ)^2 * δ := by
  induction L with
  | nil => simp [sample]
  | cons w L ih =>
    have hw := hL w List.mem_cons_self
    have hl := hL.tail
    have ht := ih hl (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [sample_tail_first]
    calc
      _ ≤ sample L (fun p => (if p.Pairwise R then 0 else 1) + (L.length : ℝ) * δ) := by
        refine sample_mono hl.pos fun p hp => ?_
        simpa only [hp.length_eq] using separation_head R hw hδ (h w List.mem_cons_self) p
      _ ≤ _ := by
        rw [sample_add,sample_const hl,List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith only [ht,hδ,mul_nonneg (Nat.cast_nonneg L.length) hδ]

theorem sample_close (hL : Probability L) (hδ : 0 ≤ δ)
    (h : ∀ w ∈ L, ∀ y, sum w (fun x => if R x y then 0 else 1) ≤ δ)
    {ε C c : ℝ} {f : List I → ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hall : ∀ p, Picks L p → |f p - c| ≤ C)
    (hgood : ∀ p, Picks L p → p.Pairwise R → |f p - c| ≤ ε) :
    |sample L f - c| ≤ ε + C * ((L.length : ℝ)^2 * δ) := by
  have he := abs_sample_le hL.pos (fun p => f p - c)
  rw [sample_sub,sample_const hL] at he
  refine he.trans ?_
  calc
    _ ≤ sample L (fun p => ε + C * (if p.Pairwise R then 0 else 1)) := by
      refine sample_mono hL.pos fun p hp => ?_
      by_cases hr : p.Pairwise R
      · rw [ite_eq_left hr,mul_zero,add_zero]
        exact hgood p hp hr
      · rw [ite_eq_right hr,mul_one]
        exact (hall p hp).trans (le_add_of_nonneg_left hε)
    _ ≤ _ := by
      rw [sample_add,sample_const hL,sample_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (separation R hL hδ h) hC)

/-- Sample the two signs independently, testing separation on their
concatenation. The cutoff therefore controls conflicts within each
list and between the two lists. -/
theorem sample_pair_close {P N : List (I →₀ ℝ)} (hP : Probability P) (hN : Probability N)
    (hδ : 0 ≤ δ) (h : ∀ w ∈ P ++ N, ∀ y, sum w (fun x => if R x y then 0 else 1) ≤ δ)
    {ε C c : ℝ} {f : List I → List I → ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hall : ∀ p q, Picks P p → Picks N q → |f p q - c| ≤ C)
    (hgood : ∀ p q, Picks P p → Picks N q → (p ++ q).Pairwise R → |f p q - c| ≤ ε) :
    |sample P (fun p => sample N (fun q => f p q)) - c| ≤
      ε + C * (((P ++ N).length : ℝ)^2 * δ) := by
  let F (l : List I) := f (l.take P.length) (l.drop P.length)
  have he : sample (P ++ N) F = sample P (fun p => sample N (fun q => f p q)) := by
    rw [sample_append]
    refine sample_congr fun p hp => sample_congr fun q _ => ?_
    simp only [F,← hp.length_eq,List.take_left,List.drop_left]
  have hs (l : List I) (hl : Picks (P ++ N) l) :
      Picks P (l.take P.length) ∧ Picks N (l.drop P.length) :=
    ⟨by simpa only [Picks,List.take_left] using List.forall₂_take P.length hl,
      by simpa only [Picks,List.drop_left] using List.forall₂_drop P.length hl⟩
  rw [← he]
  refine sample_close R (hP.append hN) hδ h hε hC
    (fun l hl => hall _ _ (hs l hl).1 (hs l hl).2) ?_
  intro l hl hr
  exact hgood _ _ (hs l hl).1 (hs l hl).2 (by rwa [List.take_append_drop])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
