module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Support

/-! Charge an initial or a final interval of the actual local clock.
Either price decreases when the cell is enlarged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} {F : Reading I} {Y B : Finset I} {m : ℝ} {q r t : I → ℝ}

def edge (Y : Finset I) (m : ℝ) (F : Reading I) (q t : I → ℝ) :=
  sample Y m (fun _ => m) F q t + sample Y m (Marked.stay Y) F q t

theorem measurable_edge (Y : Finset I) (m : ℝ) (hf : Measurable F) :
    Measurable (Function.uncurry (edge Y m F)) :=
  (measurable_sample Y m measurable_const hf).add
    (measurable_sample Y m (measurable_stay Y) hf)

theorem elapsed (h : t ≤ r) (hy : Y ⊆ B) :
    Marked.stay Y t - Marked.stay Y r ≤ Marked.stay B t - Marked.stay B r := by
  simp only [Marked.stay,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg hy fun i _ _ =>
    sub_nonneg.mpr (sub_le_sub_left (h i) _)

theorem stay_nonneg (Y : Finset I) (h : r ≤ 1) : 0 ≤ Marked.stay Y r :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h i)

theorem stay_subset (h : r ≤ 1) (hy : Y ⊆ B) : Marked.stay Y r ≤ Marked.stay B r :=
  Finset.sum_le_sum_of_subset_of_nonneg hy fun i _ _ => sub_nonneg.mpr (h i)

theorem early (F : Reading I) (hr : r ≤ 1) (hh : Marked.stay Y r ≤ m) :
    F t ≤ edge Y m F r t := by
  rw [edge,sample,ite_eq_left ⟨by rw [sub_self]; exact stay_nonneg _ hr,hh⟩]
  exact le_self_add

theorem late (F : Reading I) (ht : t ≤ r)
    (hh : Marked.stay Y t - Marked.stay Y r ≤ m) :
    F t ≤ edge Y m F r t := by
  have ha : Marked.stay Y t - m ≤ Marked.stay Y r := by linarith only [hh]
  unfold edge sample
  refine le_trans ?_ le_add_self
  exact (ite_eq_left ⟨ha,stay_mono _ ht⟩).ge

theorem edge_subset (F : Reading I) (hy : Y ⊆ B) (hr : r ≤ 1) (ht : t ≤ r) :
    edge B m F r t ≤ edge Y m F r t := by
  unfold edge sample
  apply add_le_add
  · split
    · rename_i h
      rw [ite_eq_left ⟨by rw [sub_self]; exact stay_nonneg _ hr,(stay_subset hr hy).trans h.2⟩]
    exact bot_le
  split
  · rename_i h
    have he := elapsed ht hy
    rw [ite_eq_left ⟨by linarith only [he,h.1],stay_mono _ ht⟩]
  exact bot_le

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
    {J K : (I → ℝ) → Reading I}

theorem arm_add (x : I) (U : I × I) (hk : Measurable (Function.uncurry K))
    (J : (I → ℝ) → Reading I) (u v : List I) :
    arm g x U (fun q t => K q t + J q t) u v =
      arm g x U K u v + arm g x U J u v := by
  have hm : Measurable fun p => integrate v (K p) p :=
    measurable_integrate' _ (F := K) hk measurable_id
  have he (q) : integrate v (fun t => K q t + J q t) q =
      integrate v (K q) q + integrate v (J q) q :=
    integrate_add v (hk.comp measurable_prodMk_left) _ q
  simp only [arm,he,integrate_add u hm,mul_add,div_eq_mul_inv,add_mul]

theorem cost_add (x : I) (U : I × I) (hk : Measurable (Function.uncurry K))
    (J : (I → ℝ) → Reading I) :
    cost g x U (fun q t => K q t + J q t) = cost g x U K + cost g x U J := by
  simp only [cost,arm_add g x U hk,tsum_add]

theorem cost_mono (x : I) (U : I × I)
    (h : ∀ r, 0 ≤ r → r ≤ 1 → ∀ t, 0 ≤ t → t ≤ r → J r t ≤ K r t) :
    cost g x U J ≤ cost g x U K := by
  refine tsum_le_tsum fun u => tsum_le_tsum fun v => ENNReal.div_le_div_right
    (mul_le_mul_right ?_ _) _
  refine integrate_mono u zero_le_one le_rfl fun r hr h1 => ?_
  exact supported (D := fun _ => True) hr (fun _ _ => trivial) fun t ht =>
    h r hr h1 t ht.1 ht.2.1

theorem edge_sum (Y : Finset I) (U : I × I) (m : ℝ) :
    (∑ x ∈ Y, cost g x U (edge Y m (Z g))) ≤
      ENNReal.ofReal (2*m) * ∑' w, if ∃ i ∈ w, i ∈ Y then ordinary g 1 U.1 U.2 w else 0 := by
  have he (x : I) := cost_add g x U (measurable_sample Y m (h := fun _ => m)
    measurable_const (measurable_Z g)) (sample Y m (Marked.stay Y) (Z g))
  unfold edge
  simp only [he,Finset.sum_add_distrib]
  refine (add_le_add (cost_le g Y U m (h := fun _ => m) measurable_const)
    (cost_le g Y U m (measurable_stay Y))).trans_eq ?_
  rw [← two_mul,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
end
