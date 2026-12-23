module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Square

/-! A leg with a longer tail. The reading of two consecutive paths only falls with the radii, so the tail beyond its first mark splits off with constant one, as an arm at that mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E) {r : I → ℝ}

/-- Two consecutive paths read half of a double leg against two single ones. -/
theorem run_double (y z e : I) (hr : 0 ≤ r) : 2 * run g [(y,z),(z,e)] r = Z g r *
    ENNReal.ofReal (Sector.residual g r (Occupation.double z) (Pi.single e 1 + Pi.single y 1)) := by
  have h := first_eq g 0 (spot z) (spot e) 0 1 1 y hr
  rw [show (1:ℕ)-1 = 0 from rfl] at h
  have hz : zeroth g 0 (spot z) (spot e) 0 0 0 = Z g := by
    funext s
    simp only [zeroth,word,tally,lab,dbl,add_zero,seen_zero]
  rw [hz] at h
  simp only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_one,mul_one] at h
  have hA : act (arm g (spot y) (spot z) (spot e)) (Z g) r = run g [(y,z),(z,e)] r := by
    rw [act_arm g _ _ _ (measurable_Z g),spot_sum,act_both,act_both]
    rfl
  rw [← hA,← h]
  simp only [first,word,tally,lab,dbl,zero_add,add_zero]
  rw [spot_sum,spot_sum]
  rfl

theorem run_cap (y z e : I) (hr : 0 ≤ r) (hu : r ≤ 1) :
    run g [(y,z),(z,e)] r ≤ run g [(y,z),(z,e)] 1 / Z g 1 * Z g r := by
  have h₁ := run_double g y z e hr
  have h₂ := run_double g y z e (r := 1) zero_le_one
  have h₃ : 2 * (run g [(y,z),(z,e)] 1 / Z g 1) =
      ENNReal.ofReal (Sector.residual g 1 (Occupation.double z) (Pi.single e 1 + Pi.single y 1)) := by
    rw [← mul_div_assoc,h₂,mul_comm,ENNReal.mul_div_cancel_right (Z_pos g 1).ne' (Z_top g 1)]
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp ?_
  rw [h₁,← mul_assoc,h₃,mul_comm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Sector.residual_mono g hu _ _)) _

/-- The exact splitting inequality for a tail of two paths. -/
theorem walk_split (l : List (I × I)) (y z e : I) :
    walk g (l ++ [(y,z),(z,e)]) ≤ walk g l * walk g [(y,z),(z,e)] := by
  let c := run g [(y,z),(z,e)] 1 / Z g 1
  have hc : c ≠ ∞ := (run_below g _).top ENNReal.one_ne_top
  have h (l : List (I × I)) : ∀ r, 0 ≤ r → r ≤ 1 →
      run g (l ++ [(y,z),(z,e)]) r ≤ c * run g l r := by
    induction l with
    | nil => exact fun r hr hu => run_cap g y z e hr hu
    | cons p l ih =>
      intro r hr hu
      rw [List.cons_append,run,run,← act_scale _ (run_measurable g l)]
      exact Marks.below _ hr fun s hs hv => ih s hs (hv.trans hu)
  have hh := ENNReal.toReal_mono (by
    rw [mul_div_assoc]
    exact ENNReal.mul_ne_top hc ((run_below g l).top ENNReal.one_ne_top))
    (ENNReal.div_le_div_right (h l 1 zero_le_one le_rfl) (Z g 1))
  rw [mul_div_assoc,ENNReal.toReal_mul,mul_comm] at hh
  exact hh
end

namespace Place
variable {P : Type} (A : Place P) (x : A.I) {a ψ ψ' b : A.I → ℝ}

/-- The tail beyond the first mark costs at most the arm at this mark. -/
theorem legTail_le (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hψ' : 0 ≤ ψ') (hb : 0 ≤ b) :
    A.legTail x a ψ ψ' b ≤ A.double x * weigh a fun c => weigh ψ fun y =>
      walk A.graph [(x,c),(x,y)] * weigh ψ' fun y' => weigh b fun c' =>
        walk A.graph [(y,y'),(y',c')] := by
  refine mul_le_mul_of_nonneg_left (weigh_mono ha fun c => weigh_mono hψ fun y => ?_)
    (A.double_nonneg x)
  rw [← weigh_mul]
  refine weigh_mono hψ' fun y' => ?_
  rw [← weigh_mul]
  exact weigh_mono hb fun c' => walk_split A.graph [(x,c),(x,y)] y y' c'

theorem legTail_eq (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) : A.double x * nu A.graph
    (act (mix A.graph (spot x) a) (act (tail A.graph ψ b x) (Z A.graph))) =
      A.legTail x a ψ ψ b := by
  have h := run_below A.graph
  have hm := run_measurable A.graph
  choose e he hE using fun y => capped_arm A.graph (ψ := ψ) (spot_nonneg y) hb
  have hK (y : A.I) : Capped A.graph (cat (mix A.graph (spot x) (spot y))
      (arm A.graph (spot y) ψ b)) (e y) := by
    have := (capped_bare A.graph x y).cat (hE y)
    intro r hr hu
    have h₁ := this r hr hu
    rw [act_cat _ _ (measurable_Z _)] at h₁
    rwa [act_cat _ _ (measurable_Z _),act_both,← mul_one (e y)]
  let d := ∑ y, e y
  have hd : d ≠ ∞ := ENNReal.sum_ne_top.mpr fun y _ => he y
  have hK' (y : A.I) : Capped A.graph (cat (mix A.graph (spot x) (spot y))
      (arm A.graph (spot y) ψ b)) d :=
    (hK y).weaken (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ y))
  have hT : Capped A.graph (tail A.graph ψ b x) (∑ y, ENNReal.ofReal (ψ y) * d) :=
    capped_blend hK'
  have ht : (∑ y, ENNReal.ofReal (ψ y) * d) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd
  refine congrArg (A.double x * ·) ?_
  rw [show Z A.graph = run A.graph [] from rfl,
    nu_leg ha (ENNReal.mul_ne_top ENNReal.one_ne_top ht) (hT.act (h []))]
  refine congrArg (weigh a) (funext fun c => ?_)
  rw [act_comm _ _ (hm [])]
  refine (nu_sum (d := 1*d) hψ (fun y => (hK' y).act (h [(x,c)]))
    (ENNReal.mul_ne_top ENNReal.one_ne_top hd) (act_blend _ _ _ _)).trans ?_
  refine congrArg (weigh ψ) (funext fun y => ?_)
  rw [act_cat _ _ (hm [(x,c)]),act_both,act_comm _ _ (hm [(x,c)])]
  refine (nu_arm hψ hb ENNReal.one_ne_top (h [(x,y),(x,c)]) (hm [(x,y),(x,c)]) y).trans ?_
  refine congrArg (weigh ψ) (funext fun y' => congrArg (weigh b) (funext fun c' =>
    congrArg (nu A.graph) (run_perm A.graph (l := [(y,y'),(y',c'),(x,y),(x,c)]) ?_)))
  exact (List.perm_append_comm (l₁ := [(y,y'),(y',c')]) (l₂ := [(x,y),(x,c)])).trans
    (List.Perm.swap ..)
end Place

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
