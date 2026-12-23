module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Vanish

/-! A ring at a site reads half of the double response between the site and the mark. Its average over the sites is a signed word of one pair, so its deficit fades after any number of marked chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {l : Filter ι} {U : Ultrafilter ι}

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E) {r : I → ℝ}

/-- The double response between two sites. -/
def twin (r : I → ℝ) (x y : I) : ℝ := Sector.residual g r (Occupation.double y) (Occupation.double x)

theorem twin_nonneg (r : I → ℝ) (x y : I) : 0 ≤ twin g r x y := Sector.residual_nonneg ..

theorem twin_mono (hu : r ≤ 1) (x y : I) : twin g r x y ≤ twin g 1 x y :=
  Sector.residual_mono g hu _ _

theorem ring_twin (x : I) (ψ : I → ℝ) (hr : 0 ≤ r) :
    2 * act (ring g x ψ) (Z g) r =
      Z g r * ∑ y, ENNReal.ofReal (ψ y) * ENNReal.ofReal (twin g r x y) := by
  have h := second_eq g 0 ψ 0 0 0 1 x hr
  have hz : zeroth g 0 ψ 0 0 0 0 = Z g := by
    funext s
    simp only [zeroth,word,tally,lab,dbl,add_zero,seen_zero]
  rw [show (1:ℕ)-1 = 0 from rfl,hz] at h
  simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add,Nat.cast_one,mul_one] at h
  rw [← h,Finset.mul_sum]
  simp only [second,word,tally,lab,dbl]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm]
  congr 1
  simp only [zero_add,add_zero]
  rfl

/-- The deficit of the averaged rings. -/
def hollow (χ ψ : I → ℝ) (r : I → ℝ) : ℝ≥0∞ := ∑ x, ENNReal.ofReal (χ x) *
  ∑ y, ENNReal.ofReal (ψ y) * ENNReal.ofReal ((twin g 1 x y - twin g r x y)/2)

theorem hollow_continuous (χ ψ : I → ℝ) : Continuous (hollow g χ ψ) := by
  refine continuous_finsetSum _ fun x _ => (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    (continuous_finsetSum _ fun y _ => (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp ?_)
  exact ENNReal.continuous_ofReal.comp ((continuous_const.sub
    (Sector.continuous_residual ..)).div_const 2)

theorem hollow_top (χ ψ : I → ℝ) (r : I → ℝ) : hollow g χ ψ r ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)

/-- The averaged rings on the vacuum. -/
def rings (χ ψ : I → ℝ) (F : Reading I) : Reading I := fun q =>
  ∑ x, ENNReal.ofReal (χ x) * act (ring g x ψ) F q

theorem rings_measurable (χ ψ : I → ℝ) {F : Reading I} (hF : Measurable F) :
    Measurable (rings g χ ψ F) :=
  Finset.measurable_fun_sum _ fun _ _ => (measurable_act _ hF).const_mul _

theorem ring_half (x : I) (ψ : I → ℝ) (hr : 0 ≤ r) : act (ring g x ψ) (Z g) r =
    Z g r * ∑ y, ENNReal.ofReal (ψ y) * ENNReal.ofReal (twin g r x y / 2) := by
  have h := ring_twin g x ψ hr
  have hh (y : I) : ENNReal.ofReal (twin g r x y) = 2 * ENNReal.ofReal (twin g r x y / 2) := by
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  simp only [hh,mul_left_comm _ (2:ℝ≥0∞),← Finset.mul_sum] at h
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp h

theorem rings_gap (χ ψ : I → ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    rings g χ ψ (Z g) r + Z g r * hollow g χ ψ r = rings g χ ψ (Z g) 1 / Z g 1 * Z g r := by
  have hs (x y : I) : ENNReal.ofReal (twin g r x y / 2) +
      ENNReal.ofReal ((twin g 1 x y - twin g r x y)/2) = ENNReal.ofReal (twin g 1 x y / 2) := by
    rw [← ENNReal.ofReal_add (div_nonneg (twin_nonneg g r x y) zero_le_two)
      (div_nonneg (sub_nonneg.mpr (twin_mono g hu x y)) zero_le_two)]
    congr 1
    ring
  have h₁ (q : I → ℝ) (hq : 0 ≤ q) : rings g χ ψ (Z g) q = Z g q * ∑ x, ENNReal.ofReal (χ x) *
      ∑ y, ENNReal.ofReal (ψ y) * ENNReal.ofReal (twin g q x y / 2) := by
    simp only [rings,ring_half g _ ψ hq,Finset.mul_sum,mul_left_comm (Z g q)]
  rw [h₁ r hr,h₁ 1 zero_le_one,hollow,← mul_add,← Finset.sum_add_distrib]
  simp only [← mul_add,← Finset.sum_add_distrib,hs]
  rw [mul_comm (Z g 1),mul_div_assoc,ENNReal.div_self (Z_pos g 1).ne' (Z_top g 1),mul_one,mul_comm]

/-- Rings acting on a deficit of chains are chains acting on a deficit of rings. -/
theorem rings_exchange (χ ψ a b : I → ℝ) (α m : ℕ)
    (hK : rings g χ ψ (Z g) 1 ≠ ∞) (hC : chains g a ψ b α m 1 ≠ ∞) :
    rings g χ ψ (gap g a ψ b α m) 1 = iterate (mix g b a) α
      (iterate (arm g b ψ b) m fun r => Z g r * hollow g χ ψ r) 1 := by
  let T := mix g b a
  let M := arm g b ψ b
  have hZ := measurable_Z g
  have hm : Measurable (chains g a ψ b α m) := measurable_chains ..
  have hG : Measurable (gap g a ψ b α m) := measurable_gap ..
  have hR : Measurable (rings g χ ψ (Z g)) := rings_measurable g χ ψ hZ
  have hH : Measurable fun r => Z g r * hollow g χ ψ r := hZ.mul (hollow_continuous g χ ψ).measurable
  have h₁ : rings g χ ψ (chains g a ψ b α m) 1 + rings g χ ψ (gap g a ψ b α m) 1 =
      chains g a ψ b α m 1 / Z g 1 * rings g χ ψ (Z g) 1 := by
    simp only [rings,← Finset.sum_add_distrib,Finset.mul_sum,← mul_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm,← act_scale _ hZ,← act_add _ hm]
    exact congrArg (_ * ·) (Marks.congr _ zero_le_one fun r hr hu => chains_gap g hr hu)
  have h₂ : rings g χ ψ (chains g a ψ b α m) 1 = iterate T α (iterate M m (rings g χ ψ (Z g))) 1 := by
    have hs (x : I) : act (ring g x ψ) (chains g a ψ b α m) =
        iterate T α (iterate M m (act (ring g x ψ) (Z g))) := by
      rw [chains,Marks.iterate_swap T _ α (measurable_chain hZ m),Marks.iterate_swap M _ m hZ]
    change ∑ x, ENNReal.ofReal (χ x) * act (ring g x ψ) (chains g a ψ b α m) 1 = _
    simp only [hs]
    have hx (x : I) := measurable_act (ring g x ψ) hZ
    have h₃ : iterate M m (rings g χ ψ (Z g)) = fun r => ∑ x, ENNReal.ofReal (χ x) *
        iterate M m (act (ring g x ψ) (Z g)) r := by
      funext r
      refine (Marks.iterate_sum M m Finset.univ (f := fun x r => ENNReal.ofReal (χ x) *
        act (ring g x ψ) (Z g) r) (fun x _ => (hx x).const_mul _) r).trans ?_
      exact Finset.sum_congr rfl fun x _ => Marks.iterate_scale M m (hx x) _ r
    rw [h₃,Marks.iterate_sum T α Finset.univ (f := fun x r => ENNReal.ofReal (χ x) *
      iterate M m (act (ring g x ψ) (Z g)) r) fun x _ => (measurable_chain (hx x) m).const_mul _]
    exact Finset.sum_congr rfl fun x _ => (Marks.iterate_scale T α (measurable_chain (hx x) m) _ 1).symm
  have h₃ : iterate T α (iterate M m (rings g χ ψ (Z g))) 1 +
      iterate T α (iterate M m fun r => Z g r * hollow g χ ψ r) 1 =
        rings g χ ψ (Z g) 1 / Z g 1 * chains g a ψ b α m 1 := by
    rw [← iterate_add T α (measurable_chain hR m) (measurable_chain hH m),chains,
      ← Marks.iterate_scale T α (measurable_chain hZ m)]
    refine Marks.iterate_congr _ _ zero_le_one fun r hr hu => ?_
    rw [← iterate_add M m hR hH,← Marks.iterate_scale M m hZ]
    exact Marks.iterate_congr _ _ hr fun s hs hv => rings_gap g χ ψ hs (hv.trans hu)
  have ht : rings g χ ψ (chains g a ψ b α m) 1 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.div_ne_top hC (Z_pos g 1).ne') hK)
      ((le_add_right le_rfl).trans_eq h₁)
  refine (ENNReal.add_right_inj ht).mp ?_
  rw [h₁,h₂,h₃]
  simp only [div_eq_mul_inv]
  ring
end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
