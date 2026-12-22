module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Path

/-! A comparison for the clone path sum using the available
multiplicities. The comparison function depends on physical sites
only and does not have to distinguish surviving clones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Wick
open scoped ComplexConjugate
variable {I L : Type} [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L]
variable {π : L → I} {m : ℕ} {S : Finset L} {b : I} {J : I → I → ℝ} {h : I → ℂ}

def below (m : ℕ) (n : I → ℕ) : Prop := ∀ i, n i ≤ m

structure Majorant (m : ℕ) (J : I → I → ℝ) (h : I → ℂ) (b : I)
    (U : (I → ℕ) → I → ℝ) : Prop where
  boundary : ∀ n, below m n → ∀ i, n i = 0 → 0 ≤ U n i
  step : ∀ n i, below m (n+single i) →
    advance m J b i (zero (sum J h (seed m n))) (U n) ≤ U (n+single i) i

theorem advance_mono (hj : ∀ i j, 0 ≤ J i j) (m : ℕ) (b i : I) (Z : ℝ) {v u : I → ℝ}
    (h : v ≤ u) : advance m J b i Z v ≤ advance m J b i Z u :=
  add_le_add (h i) (div_le_div_of_nonneg_right (add_le_add le_rfl
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hj i j))) (by positivity))

theorem Majorant.bound {U : (I → ℕ) → I → ℝ} (g : Majorant m J h b U)
    (hj : ∀ i j, 0 ≤ J i j) (hm : 0 < m) (hs : below m (count π S)) :
    response π m J h b S ≤ U (count π S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro i
    by_cases he : count π S i = 0
    · have hf := Finset.card_eq_zero.mp (show (fiber π S i).card = 0 from he)
      simpa only [response,total,hf,Finset.sum_empty,zero_div] using g.boundary _ hs i he
    have hp : 0 < (count π S i:ℝ) := by positivity
    have hn := normal_pos hm (count π S)
    rw [response,div_le_iff₀' (by positivity),total]
    apply le_of_mul_le_mul_left _ hp
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (g := fun _ =>
      (m:ℝ)*normal m (count π S)*U (count π S) i) ?_) ?_
    · intro x hx
      obtain ⟨hx',hi⟩ := mem_fiber.mp hx
      have hk := count_le π (Finset.erase_subset x S)
      have hr := ih _ (Finset.erase_ssubset hx') (fun j => (hk j).trans (hs j))
      have ht := g.step (count π (S.erase x)) i (by rwa [count_erase hx' hi])
      rw [count_erase hx' hi] at ht
      rw [cost_step π J h hm b hx,← mul_assoc,normal_erase hm hx' hi]
      exact mul_le_mul_of_nonneg_left ((advance_mono hj m b i _ hr).trans ht) (by positivity)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact le_rfl

theorem full_count (m : ℕ) (i : I) :
    count (Prod.fst : I × Fin m → I) Finset.univ i = m := by
  let f : Fin m → I × Fin m := fun j => (i,j)
  have he : fiber Prod.fst Finset.univ i = Finset.univ.image f := by
    ext ⟨x,j⟩
    simp [mem_fiber,f,eq_comm]
  rw [count,he,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    Finset.card_univ,Fintype.card_fin]

theorem finite_bound {U : (I → ℕ) → I → ℝ} (g : Majorant m J h b U)
    (hj : ∀ i j, 0 ≤ J i j) (hm : 0 < m) (hc : Factors (rates m J))
    (a : I) (u : ℂ) (hu : ‖u‖ = 1)
    (hf : 0 < zero (sum J h (seed m fun _ => m))) :
    fluctuation (sum J h (seed m fun _ => m)) a b u ≤
      zero (sum J h (seed m fun _ => m)) * U (fun _ => m) a := by
  let τ := (Prod.fst : I × Fin m → I)
  let T := (Finset.univ : Finset (I × Fin m))
  have he : count τ T = fun _ => m := funext (full_count m)
  have hp := normal_pos (I := I) hm (fun _ => m)
  have hv : 0 < value T (table τ m J h) := by
    rw [value_eq τ J h hm,he]
    exact mul_pos hp hf
  have hh := gram_bound (hc.map τ) (lift τ m h) (direction τ m a u) (direction τ m b u) hv
  change covariance T _ _ (table τ m J h) ≤ value T (table τ m J h) *
    charge _ _ _ T (table τ m J h) at hh
  rw [covariance_eq τ J h hm,value_eq τ J h hm,path_charge τ J h hm a b T u hu,he] at hh
  have hs : below m (count τ T) := by rw [he]; exact fun _ => le_rfl
  have ht := g.bound hj hm hs a
  rw [he] at ht
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  refine hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp.le)
    (mul_pos hp hf).le).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
