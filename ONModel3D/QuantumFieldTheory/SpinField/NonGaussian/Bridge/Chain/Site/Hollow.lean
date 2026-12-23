module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Ring

/-! The averaged ring of one pair is half of its signed word without ordinary legs. The losses of signed words therefore control the deficit of the rings behind marked chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {l : Filter ι} {U : Ultrafilter ι}

namespace Place
variable (A : Place P) (n k : ℕ)

/-- The neutral word of the averaged unit and one mark window. -/
abbrev bond : (A.I → ℝ) → ℝ :=
  (A.pair k).word (Sources.base (A.pair k) 0 0) Finset.univ {false}

theorem bond_eq (r : A.I → ℝ) :
    A.bond k r = ∑ x, A.centre x * ∑ y, A.mark k y * twin A.graph r x y := by
  have hs : (Finset.univ \ {false} : Finset Bool) = {true} := by decide
  change ∑ Y : Bool → A.I, (∏ j, Panel.weight (A.pair k).W Finset.univ j (Y j)) *
    Signed.signed A.graph [] [] (Probe.doubled Y {false}) (Probe.doubled Y (Finset.univ \ {false})) r = _
  rw [hs,← (Equiv.boolArrowEquivProd A.I).symm.sum_comp,Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_bool,signed_nil]
  simp only [Panel.weight,Finset.mem_univ,ite_true,Probe.doubled,Finset.sum_singleton,
    Equiv.boolArrowEquivProd,Equiv.coe_fn_symm_mk]
  exact mul_assoc ..

/-- A nonnegative double average over the sites and a mark window. -/
def dual (χ ψ : A.I → ℝ) (f : A.I → A.I → ℝ) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (χ x) * ∑ y, ENNReal.ofReal (ψ y) * ENNReal.ofReal (f x y)

theorem dual_real {χ ψ : A.I → ℝ} (hχ : 0 ≤ χ) (hψ : 0 ≤ ψ) {f : A.I → A.I → ℝ}
    (hf : ∀ x y, 0 ≤ f x y) :
    A.dual χ ψ f = ENNReal.ofReal (∑ x, χ x * ∑ y, ψ y * f x y) := by
  have hi (x : A.I) : 0 ≤ ∑ y, ψ y * f x y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hψ y) (hf x y)
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hχ x) (hi x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_mul (hχ x),ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hψ y) (hf x y)]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_mul (hψ y)).symm)

theorem dual_marks (f : A.I → A.I → ℝ) : A.dual A.centre (A.marks n) f =
    ∑ k ∈ Finset.range n, A.dual A.centre (A.mark k) f := by
  have hm (y : A.I) : ENNReal.ofReal (A.marks n y) =
      ∑ k ∈ Finset.range n, ENNReal.ofReal (A.mark k y) := by
    rw [marks,Finset.sum_apply,ENNReal.ofReal_sum_of_nonneg fun k _ => A.mark_nonneg k y]
  simp only [dual,hm,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]

theorem hollow_bond {r : A.I → ℝ} (hu : r ≤ 1) :
    hollow A.graph A.centre (A.mark k) r = ENNReal.ofReal ((A.bond k 1 - A.bond k r)/2) := by
  refine (A.dual_real A.centre_nonneg (A.mark_nonneg k) fun x y =>
    div_nonneg (sub_nonneg.mpr (twin_mono A.graph hu x y)) zero_le_two).trans ?_
  congr 1
  rw [bond_eq,bond_eq,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub,← Finset.sum_sub_distrib,mul_div_assoc,Finset.sum_div]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => by ring)

theorem rings_dual (ψ : A.I → ℝ) : rings A.graph A.centre ψ (Z A.graph) 1 / Z A.graph 1 =
    A.dual A.centre ψ fun x y => twin A.graph 1 x y / 2 := by
  simp only [rings,ring_half A.graph _ ψ zero_le_one,mul_left_comm _ (Z A.graph 1),← Finset.mul_sum]
  rw [mul_div_assoc,mul_comm,ENNReal.div_mul_cancel (Z_pos A.graph 1).ne' (Z_top A.graph 1)]
  rfl

theorem rings_marks : rings A.graph A.centre (A.marks n) (Z A.graph) 1 / Z A.graph 1 =
    ∑ k ∈ Finset.range n, ENNReal.ofReal (A.bond k 1 / 2) := by
  rw [rings_dual,dual_marks]
  refine Finset.sum_congr rfl fun k _ => (A.dual_real A.centre_nonneg (A.mark_nonneg k) fun x y =>
    div_nonneg (twin_nonneg A.graph 1 x y) zero_le_two).trans ?_
  congr 1
  rw [bond_eq,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_div_assoc,Finset.sum_div]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => by ring)

theorem after_sum (A : Trial Empty) (k : ℕ) {K : Type*} (S : Finset K)
    {f : K → (A.I → ℝ) → ℝ≥0∞} (hf : ∀ j, Continuous (f j)) :
    after A k (fun r => ∑ j ∈ S, f j r) = ∑ j ∈ S, after A k (f j) := by
  simp only [after,Finset.mul_sum]
  rw [Marks.iterate_sum _ _ S (f := fun j r => Z A.graph r * f j r) fun j _ =>
    (measurable_Z _).mul (hf j).measurable]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem after_hollow (j : ℕ) : after (A.full n) j (hollow A.graph A.centre (A.marks n)) =
    ∑ k ∈ Finset.range n, after (A.full n) j (hollow A.graph A.centre (A.mark k)) := by
  rw [← after_sum (A.full n) j (Finset.range n)
    (f := fun k => hollow A.graph A.centre (A.mark k)) fun k => hollow_continuous ..]
  exact congrArg (after (A.full n) j) (funext fun r => A.dual_marks n _)

end Place

variable {A : ι → Place P} {C : P → ℝ} {D : ℝ}

theorem Regular.bond_bound (h : Regular A C D l) (k : ℕ) :
    ∃ B : ℝ, ∀ᶠ i in l, 0 ≤ (A i).bond k 1 ∧ (A i).bond k 1 ≤ B :=
  (h.pair k).word_bound (s := fun i => Sources.base ((A i).pair k) 0 0) (m := 0)
    (fun _ => rfl) zero_le_one (Finset.subset_univ _)

/-- The deficit of one averaged ring fades after any number of chains. -/
theorem Regular.fade_bond (h : Regular A C D l) (n k j : ℕ) :
    Tendsto (fun i => after ((A i).full n) j (hollow (A i).graph (A i).centre ((A i).mark k)))
      l (𝓝 0) := by
  have hh := (h.pair k).word_loss (s := fun i => Sources.base ((A i).pair k) 0 0) (m := 0)
    (fun _ => rfl) (Finset.subset_univ {false}) j ∅
  have ht := ENNReal.tendsto_ofReal (hh.div_const 2)
  rw [zero_div,ENNReal.ofReal_zero] at ht
  refine ht.congr fun i => ?_
  have hf := ((A i).pair k).falls_word (Sources.base ((A i).pair k) 0 0) Finset.univ {false}
  have hc : Continuous fun r => ((A i).bond k 1 - (A i).bond k r)/2 :=
    (continuous_const.sub hf.cont).div_const 2
  have he := after_integral ((A i).pair k) j hc fun r hr hu =>
    div_nonneg (sub_nonneg.mpr (hf.below r hr hu)) zero_le_two
  have h₁ : after ((A i).full n) j (hollow (A i).graph (A i).centre ((A i).mark k)) =
      after ((A i).pair k) j fun r => ENNReal.ofReal (((A i).bond k 1 - (A i).bond k r)/2) :=
    congrArg (· / _) (Marks.iterate_congr _ _ zero_le_one fun r _ hu =>
      congrArg (Z (A i).graph r * ·) ((A i).hollow_bond k hu))
  rw [h₁,he,Trial.loss,← integral_div]
  simp only [Trial.product,Marks.total,Finset.prod_empty,one_mul]
  rfl

/-- The value of the averaged rings on the vacuum stays bounded. -/
theorem Regular.rings_bound (h : Regular A C D l) (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in l,
    rings (A i).graph (A i).centre ((A i).marks n) (Z (A i).graph) 1 / Z (A i).graph 1 ≤
      ENNReal.ofReal B := by
  choose B hB using h.bond_bound
  refine ⟨max (∑ k ∈ Finset.range n, B k/2) 0,le_max_right ..,?_⟩
  filter_upwards [(Finset.eventually_all (Finset.range n)).mpr fun k _ => hB k] with i hi
  rw [(A i).rings_marks,← ENNReal.ofReal_sum_of_nonneg fun k hk => div_nonneg (hi k hk).1 zero_le_two]
  exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun k hk =>
    div_le_div_of_nonneg_right (hi k hk).2 zero_le_two).trans (le_max_left ..))

theorem Regular.fade_rings (h : Regular A C D l) (n k j : ℕ) :
    Tendsto (fun i => after ((A i).full n) k fun r => spent ((A i).full n).V 1 r^j *
      hollow (A i).graph (A i).centre ((A i).marks n) r) l (𝓝 0) := by
  obtain ⟨B,hB₀,hB⟩ := h.rings_bound n
  refine fade_marked (h.full n) k j (fun i => hollow_continuous _ _ _)
    (fun i => hollow_top _ _ _) (B := B) (hB.mono fun i hi r hr hu => ?_) ?_
  · refine ENNReal.toReal_le_of_le_ofReal hB₀ (le_trans ?_ hi)
    have := (le_add_left le_rfl).trans_eq (rings_gap (A i).graph (A i).centre ((A i).marks n) hr hu)
    rw [mul_comm] at this
    exact (ENNReal.mul_le_mul_iff_left (Z_pos _ r).ne' (Z_top _ r)).mp this
  · have ht := tendsto_finsetSum (Finset.range n) fun k' _ => h.fade_bond n k' k
    rw [Finset.sum_const_zero] at ht
    exact ht.congr fun i => ((A i).after_hollow n k).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
