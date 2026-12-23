module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Mark

/-! Compose path kernels before they act. A composite leg follows a path to a marked site and then to a window, and a ring returns to its starting site. All of them act as one nonnegative sum of word integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {F H : Reading I} {b c : Kernel I}

/-- Every splitting of a word into a word of b followed by a word of c. -/
def cat (b c : Kernel I) : Kernel I := fun u =>
  ∑' p : List I × List I, if p.1 ++ p.2 = u then b p.1 * c p.2 else 0

omit [Fintype I] in
theorem act_cat [Countable I] (b c : Kernel I) (hF : Measurable F) :
    act (cat b c) F = act b (act c F) := by
  funext q
  have hm (v) : Measurable fun y => c v * integrate v F y :=
    (measurable_integrate v hF).const_mul _
  have hs (u : List I) : cat b c u * integrate u F q =
      ∑' p : List I × List I, if p.1 ++ p.2 = u then
        b p.1 * (c p.2 * integrate (p.1++p.2) F q) else 0 := by
    rw [cat,← ENNReal.tsum_mul_right]
    refine tsum_congr fun p => ?_
    split
    · next h => rw [h,mul_assoc]
    · rw [zero_mul]
  have hv (u : List I) : integrate u (act c F) q =
      ∑' v, c v * integrate (u++v) F q := by
    unfold act
    rw [integrate_sum u hm]
    exact tsum_congr fun v => by rw [integrate_smul u (measurable_integrate v hF),integrate_append]
  rw [act,act]
  simp only [hs,hv]
  rw [tsum_comm]
  simp only [tsum_ite_eq']
  rw [tsum_prod (f := fun u v => b u * (c v * integrate (u++v) F q))]
  exact tsum_congr fun u => ENNReal.tsum_mul_left

/-- A finite nonnegative combination of kernels. -/
def blend {K : Type*} [Fintype K] (c : K → ℝ≥0∞) (b : K → Kernel I) : Kernel I :=
  fun u => ∑ y, c y * b y u

omit [Fintype I] in
theorem act_blend {K : Type*} [Fintype K] (c : K → ℝ≥0∞) (b : K → Kernel I) (F : Reading I)
    (q : I → ℝ) : act (blend c b) F q = ∑ y, c y * act (b y) F q := by
  simp only [act,blend,Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun u => mul_assoc ..

/-- The window at a single site. -/
abbrev spot (x : I) : I → ℝ := Pi.single x 1

omit [Fintype I] in
theorem spot_nonneg (x : I) : (0 : I → ℝ) ≤ spot x := Pi.single_nonneg.mpr zero_le_one

/-- A path from the window v which is marked in ψ and ends in the window b. -/
def arm (v ψ b : I → ℝ) : Kernel I :=
  blend (fun y => ENNReal.ofReal (ψ y)) fun y => cat (mix g v (spot y)) (mix g (spot y) b)

/-- A path from x to a site of ψ and back. -/
def ring (x : I) (ψ : I → ℝ) : Kernel I :=
  blend (fun y => ENNReal.ofReal (ψ y)) fun y => cat (bare g x y) (bare g y x)

theorem act_arm (v ψ b : I → ℝ) (hF : Measurable F) (q : I → ℝ) :
    act (arm g v ψ b) F q = ∑ y, ENNReal.ofReal (ψ y) *
      act (mix g v (spot y)) (act (mix g (spot y) b) F) q := by
  rw [arm,act_blend]
  exact Finset.sum_congr rfl fun y _ => by rw [act_cat _ _ hF]

theorem act_ring (x : I) (ψ : I → ℝ) (hF : Measurable F) (q : I → ℝ) :
    act (ring g x ψ) F q = ∑ y, ENNReal.ofReal (ψ y) *
      act (bare g x y) (act (bare g y x) F) q := by
  rw [ring,act_blend]
  exact Finset.sum_congr rfl fun y _ => by rw [act_cat _ _ hF]

theorem act_spot (x : I) (h : I → ℝ) (F : Reading I) (q : I → ℝ) :
    act (mix g (spot x) h) F q = ∑ c, ENNReal.ofReal (h c) * act (bare g x c) F q := by
  rw [mix_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun j _ hj => by
    rw [spot,Pi.single_eq_of_ne hj,ENNReal.ofReal_zero,zero_mul],spot,Pi.single_eq_same,
    ENNReal.ofReal_one,one_mul]

theorem act_end (v : I → ℝ) (x : I) (F : Reading I) (q : I → ℝ) :
    act (mix g v (spot x)) F q = ∑ c, ENNReal.ofReal (v c) * act (bare g c x) F q := by
  rw [mix_apply]
  refine Finset.sum_congr rfl fun c _ => congrArg (_ * ·) ?_
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun j _ hj => by
    rw [spot,Pi.single_eq_of_ne hj,ENNReal.ofReal_zero,zero_mul],spot,Pi.single_eq_same,
    ENNReal.ofReal_one,one_mul]

theorem act_both (x y : I) (F : Reading I) :
    act (mix g (spot x) (spot y)) F = act (bare g x y) F := by
  funext q
  rw [act_spot,Finset.sum_eq_single_of_mem y (Finset.mem_univ _) fun j _ hj => by
    rw [spot,Pi.single_eq_of_ne hj,ENNReal.ofReal_zero,zero_mul],spot,Pi.single_eq_same,
    ENNReal.ofReal_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
