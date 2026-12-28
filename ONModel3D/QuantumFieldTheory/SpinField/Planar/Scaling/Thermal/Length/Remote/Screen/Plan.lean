module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Mono
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Revive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Test

/-! Charge a first approach using a weight on its strict prefix.
All continuations on the field side may use this majorant. On
the ordinary side every continuation may increase the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open MeasureTheory NonGaussian NonGaussian.Bridge Weak
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : NonGaussian.Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A B : I → Prop}

def ticket (q : I → ℝ) (a b : I) (A : I → Prop)
    (W : Cut A (· ≠ b) → ℝ≥0∞) (F : I → (I → ℝ) → ℝ≥0∞) :=
  ∑' p, W p * arrival G q a p.val.2 p.val.1 (fun h => F p.val.2 (h 0))

omit [Fintype I] [DecidableEq I] in
theorem mark_tail (h : ∀ i, B i → A i) (p : Cut A (· ≠ b)) (v : List I) :
    priorMark b B (p.word v) = priorMark b B (p.val.2 :: v) := by
  have he (x : I) (hx : x ∈ p.val.1) : ¬B x := fun hb => p.property.2.1 x hx (h x hb)
  unfold priorMark Cut.word
  exact if_congr ((Height.first_append_iff he).trans (and_iff_right p.property.2.2)) rfl rfl

theorem from_hit (a : I) (h : ∀ i, B i → A i)
    {σ : List I → ℝ≥0∞} {W : Cut A (· ≠ b) → ℝ≥0∞}
    (hw : ∀ (p : Cut A (· ≠ b)) v, σ (p.word v) ≤ W p) :
    tested G q a b (fun w => σ w * priorMark b B w) ≤
      ticket G q a b A W (fun j r => reach G r j b B) := by
  have hs (w : List I)
      (hm : σ w * priorMark b B w * NonGaussian.Bridge.ordinary G q a b w ≠ 0) :
      Height.First A (· ≠ b) w := by
    have hp : Height.First B (· ≠ b) w := by
      by_contra hn
      exact hm (by rw [priorMark,ite_eq_right hn,mul_zero,zero_mul])
    exact hp.weaken h (fun _ h' => h')
  rw [tested,Cut.supported _ hs,ticket]
  refine tsum_le_tsum fun p => ?_
  rw [show (fun t : History I => reach G (t 0) p.val.2 b B) =
    (fun t => tested G (t 0) p.val.2 b (priorMark b B)) from rfl,
    ← arrival_tested,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => ?_
  rw [mul_assoc,mark_tail h p]
  exact mul_le_mul_left (hw p v) _

theorem to_label (hq : 0 ≤ q) (a y : I)
    {σ : List I → ℝ≥0∞} {W : Cut A (· ≠ b) → ℝ≥0∞}
    (hw : ∀ p v, W p ≤ σ (p.word v)) :
    ticket G q a b A W (fun j r => ENNReal.ofReal (response G r j y)) ≤
      tested G q a y σ := by
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (Cut.injective (hit := A) (good := (· ≠ b))) (fun w => σ w * NonGaussian.Bridge.ordinary G q a y w))
  rw [tsum_prod',ticket]
  refine tsum_le_tsum fun p => ?_
  rw [← arrival_total G hq,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun v => mul_le_mul_left (hw p v) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
end

/-! A common expenditure on prefixes of the original field path
and of a family of ordinary bridges. The change of graph is made
only after fixing the strict prefix. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open MeasureTheory NonGaussian NonGaussian.Bridge Weak
open Weak.Choose (At no_jump reset)
open scoped ENNReal Classical

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : NonGaussian.Bridge.Graph I E)
    {q u : I → ℝ} {a b : I} {A B : I → Prop}

theorem exchange (hq : 0 ≤ q) (hu : 0 ≤ u) (hU : u ≤ 1)
    (hc : ∀ i, i ≠ b → u i = 1) (ha : ¬ A a)
    (W : Cut A (· ≠ b) → ℝ≥0∞) {F H : I → (I → ℝ) → ℝ≥0∞}
    (hm : ∀ j, Measurable (H j))
    (he : ∀ j r, At G (u*q) b A j r → F j (Function.update r b (q b)) ≤ H j r) :
    ticket G q a b A W F ≤ ticket G (u*q) a b A W H := by
  refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
  by_cases hs : ∃ i ∈ p.val.1, G.jump i p.val.2 ≠ 0
  · obtain ⟨i,hi,hij⟩ := hs
    have hn := p.property.2.1 i hi
    have hb := p.property.2.2 i hi
    have ht (k : I) (hk : k ∈ p.val.1) := hc k (p.property.2.2 k hk)
    refine le_trans ?_ (arrival_delete_from G hq hu hU a p.val.2 ht (hm _))
    refine arrival_mono G hq fun t ht' hd hv => ?_
    have hv' := hv b (fun h => p.property.2.2 b h rfl)
    have hh (x : I) (hx : A x) : (u * t 0) x = (u * q) x := by
      rw [Pi.mul_apply,Pi.mul_apply,hv x (fun h => p.property.2.1 x h hx)]
    have h₀ : At G (u*q) b A p.val.2 (u*t 0) :=
      ⟨⟨p.property.1,⟨i,hn,hij⟩,mul_nonneg hu ht',
        fun x => mul_le_mul_of_nonneg_left (hd x) (hu x),hh⟩,
        by rw [Pi.mul_apply,Pi.mul_apply,hv'],⟨i,hb,hn,hij⟩⟩
    simpa only [reset hc q (t 0) hv'] using he _ _ h₀
  · push Not at hs
    rw [no_jump G q (show a ≠ p.val.2 from fun e => ha (e.symm ▸ p.property.1)) hs]
    exact zero_le

theorem terminal (hq : 0 ≤ q) (a : I) (T : Finset α) (P : α → I) (C : ℝ≥0∞)
    {W : Cut A (· ≠ b) → ℝ≥0∞} {σ : α → List I → ℝ≥0∞}
    (hw : ∀ i ∈ T, ∀ p v, W p ≤ σ i (p.word v)) :
    ticket G q a b A W (fun j r => C * ∑ i ∈ T, ENNReal.ofReal (response G r j (P i))) ≤
      C * ∑ i ∈ T, tested G q a (P i) (σ i) := by
  refine le_trans ?_ (mul_le_mul_right (Finset.sum_le_sum fun i hi =>
    to_label G hq a (P i) (hw i hi)) _)
  unfold ticket
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  let f (i : α) (t : History I) := ENNReal.ofReal (response G (t 0) p.val.2 (P i))
  have hm (i : α) : Measurable (f i) :=
    ((continuous_response G _ _).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal
  have he : Measurable (fun t => ∑ i ∈ T, f i t) := Finset.measurable_sum T fun i _ => hm i
  rw [arrival_const_mul G _ _ _ _ C he,arrival_sum G T _ _ _ _ hm,
    mul_left_comm (W p) C,Finset.mul_sum]

theorem transfer (hq : 0 ≤ q) (hu : 0 ≤ u) (hU : u ≤ 1)
    (hc : ∀ i, i ≠ b → u i = 1) (ha : ¬ A a)
    (h : ∀ i, B i → A i) (T : Finset α) (P : α → I) (C : ℝ≥0∞)
    {W : Cut A (· ≠ b) → ℝ≥0∞} {σ : List I → ℝ≥0∞} {τ : α → List I → ℝ≥0∞}
    (hσ : ∀ (p : Cut A (· ≠ b)) v, σ (p.word v) ≤ W p)
    (hτ : ∀ i ∈ T, ∀ p v, W p ≤ τ i (p.word v))
    (he : ∀ j r, At G (u*q) b A j r → reach G (Function.update r b (q b)) j b B ≤
      C * ∑ i ∈ T, ENNReal.ofReal (response G r j (P i))) :
    tested G q a b (fun w => σ w * priorMark b B w) ≤
      C * ∑ i ∈ T, tested G (u*q) a (P i) (τ i) := by
  refine (from_hit G a h hσ).trans ((exchange G hq hu hU hc ha W ?_ he).trans
    (terminal G (mul_nonneg hu hq) a T P C hτ))
  exact fun j => (Finset.measurable_sum T fun i _ =>
    (continuous_response G j (P i)).measurable.ennreal_ofReal).const_mul C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

/-! A single collection of prefix weights. Supply is a pointwise
condition on crossing words. The cost is an average over complete
ordinary paths, with the original equal weights on their endpoints. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open NonGaussian NonGaussian.Bridge Weak
open Current.Twist.Row.Jump (tile mem_tile tile_subset)
open scoped ENNReal Classical

variable {I E : Type} {s t L : ℕ} {p : I → Site}

structure Plan (p : I → Site) (s t L : ℕ) where
  field : Site → List (Option I) → ℝ≥0∞
  ordinary : Site → List (Option I) → ℝ≥0∞
  charge : ∀ z, Cut (target p z (L*t)) (· ≠ none) → ℝ≥0∞
  before : ∀ z ∈ box (2*s), ∀ (e : Cut (target p z (L*t)) (· ≠ none)) v, field z (e.word v) ≤ charge z e
  after : ∀ z ∈ box (2*s), ∀ i ∈ tile t z, ∀ e v, charge z e ≤ ordinary i (e.word v)

theorem multiplicity (hs : 6*t ≤ s) (f : Site → ℝ≥0∞) :
    (∑ z ∈ box (2*s), ∑ i ∈ tile t z, f i) ≤
      (box (3*t)).card * ∑ i ∈ box (3*s), f i := by
  simp_rw [tile,Finset.sum_map]
  rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  refine Finset.sum_le_sum_of_injOn (fun z => x+z)
    (fun _ _ _ _ he => add_left_cancel he) ?_ (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
  refine Finset.image_subset_iff.mpr fun z hz => tile_subset hs hz ?_
  rw [mem_tile,add_sub_cancel_right]
  exact hx

variable [Fintype I] [Fintype E] [DecidableEq I] (a : Plan p s t L)
    (W : NonGaussian.Bridge.Graph (Option I) E) (Q : Option I → ℝ) (x : I)

def Plan.Supply (A : ℝ≥0∞) : Prop :=
  ∀ w, NonGaussian.Bridge.ordinary W Q (some x) none w ≠ 0 → Height.First (target p 0 s) (· ≠ none) w →
    A ≤ ∑ z ∈ box (2*s), a.field z w * priorMark none (target p z t) w

theorem Plan.supply {A : ℝ≥0∞} (h : a.Supply W Q x A) :
    A * reach W Q (some x) none (target p 0 s) ≤
      ∑ z ∈ box (2*s), tested W Q (some x) none
        (fun w => a.field z w * priorMark none (target p z t) w) := by
  simp only [reach,tested]
  rw [← ENNReal.tsum_mul_left,← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun w => ?_
  rw [← Finset.sum_mul]
  by_cases hw : NonGaussian.Bridge.ordinary W Q (some x) none w = 0
  · simp [hw]
  rw [priorMark]
  split
  · rename_i hm
    rw [one_mul]
    exact mul_le_mul_left (h w hw hm) _
  · simp

noncomputable def Plan.expense (P : Site → I) :=
  ∑ i ∈ box (3*s), tested W (erase*Q) (some x) (some (P i)) (a.ordinary i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
