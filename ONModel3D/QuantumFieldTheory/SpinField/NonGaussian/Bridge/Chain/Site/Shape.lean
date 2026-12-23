module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Choice

/-! The operators which leave a site along one or two paths. At a fixed site they are monotone in all windows, with a fixed power of the largest ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {v a a' ψ ψ' b b' : I → ℝ} {k k' m m' : Kernel I} {s : ℝ≥0∞} {n j : ℕ}

/-- The ways to leave a site: a leg, an arm, two legs, a leg and an arm, two arms, and a leg
with an arm behind a further mark. -/
inductive Shape
  | leg | arm | legs | cross | arms | far
  deriving DecidableEq, Fintype

/-- The number of marks on the joined chain. -/
def Shape.order : Shape → ℕ
  | leg => 0 | arm => 1 | legs => 1 | cross => 2 | arms => 3 | far => 3

/-- An arm behind a path from x to a further mark. -/
def tail (ψ b : I → ℝ) (x : I) : Kernel I :=
  blend (fun y => ENNReal.ofReal (ψ y)) fun y => cat (mix g (spot x) (spot y)) (arm g (spot y) ψ b)

/-- The operator of a shape at the site x, with legs in a and arms marked in ψ and ending in b. -/
def Shape.kernel (a ψ b : I → ℝ) (x : I) : Shape → Kernel I
  | leg => mix g (spot x) a
  | arm => Site.arm g (spot x) ψ b
  | legs => cat (mix g (spot x) a) (mix g (spot x) a)
  | cross => cat (mix g (spot x) a) (Site.arm g (spot x) ψ b)
  | arms => cat (Site.arm g (spot x) ψ b) (Site.arm g (spot x) ψ b)
  | far => cat (mix g (spot x) a) (tail g ψ b x)

/-- The operator k is below s^n times the operator m on every pair of ordered readings. -/
def Tight (s : ℝ≥0∞) (n : ℕ) (k m : Kernel I) : Prop :=
  ∀ ⦃F H : Reading I⦄, Measurable F → Measurable H → ∀ ⦃q : I → ℝ⦄, 0 ≤ q →
    (∀ r, 0 ≤ r → r ≤ q → F r ≤ H r) → act k F q ≤ s^n * act m H q

omit [Fintype I] in
theorem Tight.refl (k : Kernel I) : Tight s 0 k k := fun _ _ _ _ _ hq h => by
  rw [pow_zero,one_mul]
  exact Marks.below k hq h

omit [Fintype I] in
theorem Tight.weaken (h : Tight s n k m) (hs : 1 ≤ s) (hn : n ≤ j) : Tight s j k m :=
  fun _ _ hF hH _ hq hh => (h hF hH hq hh).trans (mul_le_mul_left (pow_le_pow_right₀ hs hn) _)

theorem Tight.cat (h : Tight s n k m) (h' : Tight s j k' m') :
    Tight s (n+j) (Site.cat k k') (Site.cat m m') := fun F H hF hH q hq hh => by
  rw [act_cat _ _ hF,act_cat _ _ hH]
  refine (h (measurable_act _ hF) ((measurable_act _ hH).const_mul (s^j)) hq fun r hr hu =>
    h' hF hH hr fun p hp hs => hh p hp (hs.trans hu)).trans_eq ?_
  rw [act_scale _ (measurable_act _ hH),pow_add,mul_assoc]

omit [Fintype I] in
theorem Tight.blend {K : Type*} [Fintype K] {c c' : K → ℝ≥0∞} {b b' : K → Kernel I}
    (hc : ∀ y, c y ≤ s * c' y) (h : ∀ y, Tight s n (b y) (b' y)) :
    Tight s (n+1) (Site.blend c b) (Site.blend c' b') := fun F H hF hH q hq hh => by
  rw [act_blend,act_blend,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => (mul_le_mul' (hc y) (h y hF hH hq hh)).trans_eq ?_
  rw [pow_succ]
  ring

theorem tight_leg (v : I → ℝ) (ha : ∀ i, ENNReal.ofReal (a i) ≤ s * ENNReal.ofReal (a' i)) :
    Tight s 1 (mix g v a) (mix g v a') := fun F H _ _ q hq h => by
  rw [mix_apply,mix_apply,Finset.mul_sum,pow_one]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul' (ha j) (Marks.below _ hq h)

theorem tight_arm (v : I → ℝ) (hψ : ∀ i, ENNReal.ofReal (ψ i) ≤ s * ENNReal.ofReal (ψ' i))
    (hb : ∀ i, ENNReal.ofReal (b i) ≤ s * ENNReal.ofReal (b' i)) :
    Tight s 2 (arm g v ψ b) (arm g v ψ' b') :=
  Tight.blend (n := 1) hψ fun _ => (Tight.refl _).cat (tight_leg g _ hb)

theorem tight_tail (x : I) (hψ : ∀ i, ENNReal.ofReal (ψ i) ≤ s * ENNReal.ofReal (ψ' i))
    (hb : ∀ i, ENNReal.ofReal (b i) ≤ s * ENNReal.ofReal (b' i)) :
    Tight s 3 (tail g ψ b x) (tail g ψ' b' x) :=
  Tight.blend (n := 2) hψ fun _ => (Tight.refl _).cat (tight_arm g _ hψ hb)

theorem tight_ring (x : I) (hψ : ∀ i, ENNReal.ofReal (ψ i) ≤ s * ENNReal.ofReal (ψ' i)) :
    Tight s 1 (ring g x ψ) (ring g x ψ') := Tight.blend (n := 0) hψ fun _ => Tight.refl _

/-- Every shape grows at most by the fourth power of the largest window ratio. -/
theorem Shape.tight (hs : 1 ≤ s) (ha : ∀ i, ENNReal.ofReal (a i) ≤ s * ENNReal.ofReal (a' i))
    (hψ : ∀ i, ENNReal.ofReal (ψ i) ≤ s * ENNReal.ofReal (ψ' i))
    (hb : ∀ i, ENNReal.ofReal (b i) ≤ s * ENNReal.ofReal (b' i)) (x : I) (t : Shape) :
    Tight s 4 (t.kernel g a ψ b x) (t.kernel g a' ψ' b' x) := by
  have hL := tight_leg g (spot x) ha
  have hA := tight_arm g (spot x) hψ hb
  cases t
  · exact hL.weaken hs (by norm_num)
  · exact hA.weaken hs (by norm_num)
  · exact (hL.cat hL).weaken hs (by norm_num)
  · exact (hL.cat hA).weaken hs (by norm_num)
  · exact hA.cat hA
  · exact hL.cat (tight_tail g x hψ hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
