module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Position
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Sum

/-! Integration in a parent-first order. The parent map stays fixed
while the label positions are summed. No factorial for the chosen
order is introduced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Duration.Power (free mem_free sum_free)
open Real

variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I}
  {x : I → LatticeBond} {order : I → ℕ} {M R : ℕ} {a C : ℝ}

/-- Configurations with the same bond box at every label. -/
def positions (I : Type) [Fintype I] [DecidableEq I] (M R : ℕ) : Finset (I → LatticeBond) :=
  Fintype.piFinset (fun _ => domain M R)

private theorem ordered_sum (ho : Function.Injective order)
    (F : I → (I → LatticeBond) → ℝ) (hf : ∀ i x, 0 ≤ F i x)
    (hs : ∀ i x z, (∀ j, order j ≤ order i → x j = z j) → F i x = F i z)
    (hC : 0 ≤ C) (h : ∀ i x, ∑ z ∈ domain M R, F i (Function.update x i z) ≤ C)
    (S : Finset I) (x : I → LatticeBond) :
    ∑ y ∈ free (domain M R) S x, ∏ i ∈ S, F i y ≤ C ^ S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S x with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have he : free (domain M R) (∅ : Finset I) x = {x} := by
        ext y
        simp [mem_free,funext_iff]
      simp [he]
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S order hS
    rw [sum_free hi]
    have hsize := Finset.card_lt_card (Finset.erase_ssubset hi)
    have step (z : LatticeBond) :
        ∑ y ∈ free (domain M R) (S.erase i) (Function.update x i z), ∏ j ∈ S, F j y ≤
          F i (Function.update x i z) * C ^ (S.erase i).card := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (ih _ hsize _ (Function.update x i z) rfl) (hf i _))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => le_of_eq ?_
      rw [← Finset.mul_prod_erase S _ hi]
      refine congrArg (· * _) (hs i _ _ fun j hj => (mem_free.mp hy).2 _ fun hj' => ?_)
      obtain ⟨hne,hjS⟩ := Finset.mem_erase.mp hj'
      exact hne (ho (hj.antisymm (hmin j hjS)))
    refine (Finset.sum_le_sum (fun z _ => step z)).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (h i x) (pow_nonneg hC _)).trans_eq ?_
    rw [← pow_succ',Finset.card_erase_add_one hi]

/-- The link of a root has logarithmic cost zero. Each other link has
only one earlier endpoint. -/
def edge (R : ℕ) (s : Finset I) (p : ↥(sᶜ) → I) (x : I → LatticeBond) (i : I) : ℝ :=
  if hi : i ∈ sᶜ then height R (gap (x i) (x (p ⟨i,hi⟩))) else 0

def charge (R : ℕ) (s : Finset I) (p : ↥(sᶜ) → I) (order : I → ℕ)
    (x : I → LatticeBond) (i : I) : ℝ :=
  max (edge R s p x i) (seen (2*spacing R (Fintype.card I)) order x i)

theorem charge_congr {p : ↥(sᶜ) → I} (hp : ∀ i, order (p i) < order i.val)
    {i : I} {z : I → LatticeBond} (h : ∀ j, order j ≤ order i → x j = z j) :
    charge R s p order x i = charge R s p order z i := by
  rw [charge,charge,seen_congr h]
  refine congrArg (max · _) ?_
  unfold edge
  split
  · rename_i hi
    rw [h i le_rfl,h (p ⟨i,hi⟩) (hp _).le]
  rfl

theorem integrate_label (M : ℕ) {p : ↥(sᶜ) → I} (hp : ∀ i, order (p i) < order i.val)
    (i : I) (x : I → LatticeBond) (hR : 0 < R) (ha : 0 ≤ a) (ha' : a < 3) :
    ∑ z ∈ domain M R, exp (a * charge R s p order (Function.update x i z) i) ≤
      cost M a * (R : ℝ)^3 := by
  by_cases hi : i ∈ sᶜ
  · have hne : p ⟨i,hi⟩ ≠ i := ne_of_apply_ne order (hp ⟨i,hi⟩).ne
    simp only [charge,edge,dite_eq_left hi,Function.update_self,Function.update_of_ne hne]
    exact integrate_max M order x i _ hR ha ha'
  refine le_trans ?_ (integrate_max M order x i (x i) hR ha ha')
  refine Finset.sum_le_sum fun z _ => exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ha)
  rw [charge, edge, dite_eq_right hi]
  exact max_le_max (height_nonneg ..) le_rfl

theorem integrate_order (M : ℕ) (ho : Function.Injective order)
    {p : ↥(sᶜ) → I} (hp : ∀ i, order (p i) < order i.val)
    (hR : 0 < R) (ha : 0 < a) (ha' : a < 3) :
    ∑ x ∈ positions I M R, ∏ i, exp (a * charge R s p order x i) ≤
      (cost M a * (R : ℝ)^3) ^ Fintype.card I := by
  let F (i : I) (x : I → LatticeBond) := exp (a * charge R s p order x i)
  have hpos := cost_pos M ha ha'
  have h := ordered_sum ho F (fun _ _ => (exp_pos _).le)
    (fun _ _ _ hx => congrArg (fun z => exp (a*z)) (charge_congr hp hx))
    (by positivity : 0 ≤ cost M a * (R : ℝ)^3)
    (fun i x => integrate_label M hp i x hR ha.le ha') Finset.univ (fun _ => (0,0))
  simpa only [positions,free,Finset.mem_univ,ite_true,Finset.card_univ] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
