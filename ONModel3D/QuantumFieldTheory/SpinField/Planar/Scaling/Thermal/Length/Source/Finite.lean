module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

/-! At each bounded scale a single entrance and an intact target
already control the one-root constant uniformly in the two external
radii, the location, the free volume and the temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open scoped ENNReal

namespace Source

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} {A : I → Prop} {M : ℝ}

/-- At the entrance site the response to itself is still one. -/
theorem first_row (hq : 0 ≤ q) (a b : I) (S : Finset α) (F : α → I)
    (hi : ∀ x, A x → q x = 1) (hf : ∀ x, A x → ∃ y ∈ S, F y = x)
    (hM : 0 ≤ M) (hv : ∀ x, A x → response G q b x ≤ M) :
    (visit G q a b A).toReal ≤ M * ∑ x ∈ S, response G q a (F x) := by
  let f (x : α) (j : I) (r : I → ℝ) := ENNReal.ofReal (response G r j (F x))
  have hm (x : α) (j : I) : Measurable (f x j) :=
    (continuous_response G j (F x)).measurable.ennreal_ofReal
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM
    (Finset.sum_nonneg fun _ _ => response_nonneg ..))).mp ?_
  rw [ENNReal.ofReal_toReal (visit_finite G hq),ENNReal.ofReal_mul hM,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..)]
  refine le_trans ?_ (mul_le_mul_right
    (Finset.sum_le_sum fun x (_ : x ∈ S) => visit_le G (a := a) (b := F x) (B := A) hq) _)
  simp_rw [visit_self G hq]
  rw [← enter_sum G S hm,← enter_mul G _ (fun j => Finset.measurable_sum _ fun x _ => hm x j)]
  refine enter_mono G hq fun j hj r hr hu he => ?_
  obtain ⟨x,hx,hx'⟩ := hf j hj
  have hs : 1 ≤ ∑ y ∈ S, f y j r := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => f y j r) (fun _ _ => zero_le) hx)
    rw [show f x j r = ENNReal.ofReal (response G r j (F x)) from rfl,hx',
      response_self G hr,he j hj,hi j hj,ENNReal.ofReal_one]
  have hu' := (response_mono G hu j b).trans ((response_comm G q j b).trans_le (hv j hj))
  exact (ENNReal.ofReal_le_ofReal hu').trans (le_mul_of_one_le_right zero_le hs)

end Source

namespace Linear

variable {β K M : ℝ} {N L i : ℕ} {hb : 0 ≤ β}

theorem Root.mono (h : Root hb K N L i) (hK : K ≤ M) : Root hb M N L i := by
  intro q z hq a b ha hb' V hV hv
  exact (h q z hq a b ha hb' V hV hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (mean_nonneg _)) hV)

theorem root_finite (hb : 0 ≤ β) (hL : 1 ≤ L) (N i : ℕ) :
    Root hb ((box (3*2^i)).card : ℝ) N L i := by
  intro q z hq a b _ _ V hV hv
  have ht : 2^i ≤ L*2^i := Nat.le_mul_of_pos_left _ hL
  have hsub (x : ↥(box N)) (hx : cube z (2^i) x) : cube z (L*2^i) x :=
    Cut.box_subset ht hx
  have hf (x : ↥(box N)) (hx : cube z (2^i) x) :
      ∃ y ∈ box (3*2^i), place N z y = x := by
    have hy : z + (x.val-z) ∈ box N := by rw [show z + (x.val-z) = x.val by abel]; exact x.property
    refine ⟨x.val-z,Cut.box_subset (show 2^i ≤ 3*2^i by omega) hx,Subtype.ext ?_⟩
    rw [place,dite_eq_left hy]
    change z + (x.val-z) = x.val
    abel
  have hu := Source.first_row (freeGraph hb (box N)) hq.nonneg a b _ _
    (A := cube z (2^i)) (fun x hx => hq.intact x (hsub x hx)) hf hV
    (fun x hx => hv x (Cut.box_subset (show 2^i ≤ 3*2^i by omega) hx))
  have hg : g β i ≤ 1 := (le_abs_self _).trans (abs_spinTwoPoint_le_one _ _)
  refine (mul_le_of_le_one_right ENNReal.toReal_nonneg hg).trans (hu.trans_eq ?_)
  have hc : 0 < ((box (3*2^i)).card : ℝ) := by rw [Pressure.box_card]; positivity
  unfold mean
  field_simp

end Linear
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
