module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Place

/-! In the base windows the deficit of independent chains fades after one more chain, also against powers of its time. The fourth-order input enters only through the masses of iterated chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {l : Filter ι} {U : Ultrafilter ι}

theorem iterate_add {I : Type} [Fintype I] [DecidableEq I] (b : Kernel I) (k : ℕ) {F H : Reading I}
    (hF : Measurable F) (hH : Measurable H) (q : I → ℝ) :
    iterate b k (fun r => F r + H r) q = iterate b k F q + iterate b k H q := by
  simpa using Marks.iterate_sum b k Finset.univ (f := ![F,H])
    (fun j _ => by fin_cases j <;> assumption) q

namespace Place
variable (A : Place P) (n α m k : ℕ)

/-- The value of independent chains in the base window and the first n mark windows. -/
def peak : ℝ≥0∞ := chains A.graph A.w (A.marks n) A.w α m 1 / Z A.graph 1

/-- The deficit of these chains. -/
abbrev dip := deficit A.graph A.w (A.marks n) A.w α m

theorem marks_le : A.marks n ≤ (A.full n).V := le_add_of_nonneg_left A.centre_nonneg

theorem centre_le : A.centre ≤ (A.full n).V := le_add_of_nonneg_right (A.marks_nonneg n)

theorem spent_le {ψ φ : A.I → ℝ} (h : ψ ≤ φ) (q r : A.I → ℝ) : spent ψ q r ≤ spent φ q r :=
  Finset.sum_le_sum fun i _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (h i)) _

theorem chains_below {F : Reading A.I} (hF : Measurable F) :
    iterate (mix A.graph A.w A.w) α (iterate (arm A.graph A.w (A.marks n) A.w) m F) 1 ≤
      iterate (mix A.graph A.w A.w) (α+m) (fun r => spent (A.full n).V 1 r^m * F r) 1 := by
  rw [Marks.iterate_plus]
  refine Marks.iterate_below _ _ zero_le_one fun r hr hu => ?_
  refine (arms_iterate A.graph A.w (A.marks n) m hF hu hr).trans ?_
  exact Marks.iterate_below _ _ hr fun s _ _ =>
    mul_le_mul_left (pow_le_pow_left' (A.spent_le (A.marks_le n) 1 s) m) _

theorem peak_le : A.peak n α m ≤ after (A.full n) (α+m) fun r => spent (A.full n).V 1 r^m := by
  refine ENNReal.div_le_div_right ((A.chains_below n α m (measurable_Z A.graph)).trans_eq ?_) _
  exact congrArg (fun H => iterate _ _ H _) (funext fun r => mul_comm ..)

theorem one_chain {r : A.I → ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    act (mix A.graph A.w A.w) (Z A.graph) r + Z A.graph r * A.dip n 1 0 r = Z A.graph r := by
  have h := chains_gap A.graph (a := A.w) (ψ := A.marks n) (b := A.w) (α := 1) (m := 0) hr hu
  have h₁ : act (mix A.graph A.w A.w) (Z A.graph) 1 / Z A.graph 1 = 1 := by
    have := iterate_div A.graph A.ordinary 1 (q := 1) zero_le_one le_rfl
    rw [show family A.graph A.w 1 1 = 1 from (A.full n).power_one,ENNReal.ofReal_one] at this
    exact this
  change act (mix A.graph A.w A.w) (Z A.graph) r + _ =
    act (mix A.graph A.w A.w) (Z A.graph) 1 / Z A.graph 1 * _ at h
  rw [h₁,one_mul] at h
  exact h

theorem dip_measurable : Measurable fun r => Z A.graph r * A.dip n α m r := measurable_gap ..

theorem after_one : after (A.full n) k (A.dip n 1 0) +
    ENNReal.ofReal ((A.full n).power (k+1)) = ENNReal.ofReal ((A.full n).power k) := by
  have h (k : ℕ) := iterate_div A.graph A.ordinary k (q := 1) zero_le_one le_rfl
  change after (A.full n) k (A.dip n 1 0) + ENNReal.ofReal (family A.graph A.w (k+1) 1) =
    ENNReal.ofReal (family A.graph A.w k 1)
  rw [← h,← h,Marks.iterate_plus]
  change iterate (mix A.graph A.w A.w) k (fun r => Z A.graph r * A.dip n 1 0 r) 1 / Z A.graph 1 +
    iterate (mix A.graph A.w A.w) k (act (mix A.graph A.w A.w) (Z A.graph)) 1 / Z A.graph 1 = _
  rw [← ENNReal.add_div,add_comm,
    ← iterate_add _ k (measurable_act _ (measurable_Z A.graph)) (A.dip_measurable n 1 0)]
  exact congrArg (· / _) (Marks.iterate_congr _ _ zero_le_one fun r hr hu => A.one_chain n hr hu)

theorem peak_step : A.peak n α m ≤ A.peak n (α+1) m +
    after (A.full n) (α+m) fun r => spent (A.full n).V 1 r^m * A.dip n 1 0 r := by
  let T := mix A.graph A.w A.w
  let M := arm A.graph A.w (A.marks n) A.w
  let F := act T (Z A.graph)
  let H : Reading A.I := fun r => Z A.graph r * A.dip n 1 0 r
  have hF : Measurable F := measurable_act _ (measurable_Z A.graph)
  have hH : Measurable H := A.dip_measurable n 1 0
  have h₁ : chains A.graph A.w (A.marks n) A.w α m 1 =
      iterate T α (iterate M m F) 1 + iterate T α (iterate M m H) 1 := by
    rw [← iterate_add T α (measurable_chain hF m) (measurable_chain hH m)]
    refine Marks.iterate_congr _ _ zero_le_one fun r hr hu => ?_
    rw [← iterate_add M m hF hH]
    exact Marks.iterate_congr _ _ hr fun s hs hv => (A.one_chain n hs (hv.trans hu)).symm
  have h₂ : iterate T α (iterate M m F) = chains A.graph A.w (A.marks n) A.w (α+1) m := by
    rw [← Marks.iterate_swap M T m (measurable_Z A.graph)]
    exact (Marks.iterate_plus T α 1 (iterate M m (Z A.graph))).symm
  rw [peak,h₁,h₂,ENNReal.add_div]
  refine add_le_add_right (ENNReal.div_le_div_right
    ((A.chains_below n α m hH).trans_eq ?_) _) _
  exact congrArg (fun G => iterate _ _ G _) (funext fun r => mul_left_comm ..)

theorem after_dip : after (A.full n) 1 (A.dip n α m) + A.peak n (α+1) m = A.peak n α m := by
  let T := mix A.graph A.w A.w
  have hm := measurable_chains A.graph A.w (A.marks n) A.w α m
  have hh : act T (fun r => Z A.graph r * A.dip n α m r) 1 +
      act T (chains A.graph A.w (A.marks n) A.w α m) 1 =
        A.peak n α m * act T (Z A.graph) 1 := by
    rw [add_comm,← act_add _ hm,← act_scale _ (measurable_Z A.graph)]
    exact Marks.congr _ zero_le_one fun r hr hu => chains_gap A.graph hr hu
  have h₁ : act T (Z A.graph) 1 / Z A.graph 1 = 1 := by
    have := iterate_div A.graph A.ordinary 1 (q := 1) zero_le_one le_rfl
    rw [show family A.graph A.w 1 1 = 1 from (A.full n).power_one,ENNReal.ofReal_one] at this
    exact this
  have := congrArg (· / Z A.graph 1) hh
  simp only [ENNReal.add_div,mul_div_assoc,h₁,mul_one] at this
  exact this

end Place

variable {A : ι → Place P} {C : P → ℝ} {D : ℝ}

theorem Regular.peak_bound (h : Regular A C D l) (n α m : ℕ) :
    ∃ B : ℝ, ∀ᶠ i in l, (A i).peak n α m ≤ ENNReal.ofReal B := by
  obtain ⟨B,hB⟩ := after_bound (h.full n) (α+m) m
  exact ⟨B,hB.mono fun i hi => ((A i).peak_le n α m).trans hi⟩

theorem Place.dip_real (A : Place P) {n α m : ℕ} {B : ℝ} (h : A.peak n α m ≤ ENNReal.ofReal B)
    (hB : 0 ≤ B) {r : A.I → ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) : (A.dip n α m r).toReal ≤ B :=
  ENNReal.toReal_le_of_le_ofReal hB ((deficit_le A.graph hr hu).trans h)

/-- The deficit of chains fades after one more chain, against every power of its time. -/
theorem Regular.fade (h : Regular A C D U) (n α m j : ℕ) :
    Tendsto (fun i => after ((A i).full n) 1 fun r =>
      spent ((A i).full n).V 1 r^j * (A i).dip n α m r) U (𝓝 0) := by
  have hc (i : ι) (α m : ℕ) : Continuous ((A i).dip n α m) := deficit_continuous ..
  have ht (i : ι) (α m : ℕ) (r) : (A i).dip n α m r ≠ ∞ := deficit_top _ _
  have hb (α m : ℕ) : ∃ B : ℝ, ∀ᶠ i in (U : Filter ι), ∀ r, 0 ≤ r → r ≤ 1 →
      ((A i).dip n α m r).toReal ≤ B := by
    obtain ⟨B,hB⟩ := h.peak_bound n α m
    exact ⟨max B 0,hB.mono fun i hi r hr hu => (A i).dip_real
      (hi.trans (ENNReal.ofReal_le_ofReal (le_max_left ..))) (le_max_right ..) hr hu⟩
  have hp (k : ℕ) : Tendsto (fun i => ((A i).full n).power k) U (𝓝 1) :=
    tendsto_pi_nhds.mp (h.full n).masses k
  have h₁ (k : ℕ) : Tendsto (fun i => after ((A i).full n) k ((A i).dip n 1 0)) U (𝓝 0) := by
    have hd := ENNReal.tendsto_ofReal ((hp k).sub (hp (k+1)))
    rw [sub_self,ENNReal.ofReal_zero] at hd
    refine hd.congr fun i => ?_
    rw [ENNReal.ofReal_sub _ (((A i).full n).power_bound _).1,← (A i).after_one n k,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  obtain ⟨B₁,hB₁⟩ := hb 1 0
  have h₂ := fade_marked (h.full n) (α+m) m (fun i => hc i 1 0) (fun i => ht i 1 0) hB₁ (h₁ _)
  obtain ⟨B₂,hB₂⟩ := h.peak_bound n (α+1) m
  obtain ⟨B₃,hB₃⟩ := hb α m
  refine fade_marked (h.full n) 1 j (fun i => hc i α m) (fun i => ht i α m) hB₃ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    (.of_forall fun _ => zero_le) (hB₂.mono fun i hi => ?_)
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi)).mp ?_
  rw [(A i).after_dip,add_comm]
  exact (A i).peak_step n α m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
