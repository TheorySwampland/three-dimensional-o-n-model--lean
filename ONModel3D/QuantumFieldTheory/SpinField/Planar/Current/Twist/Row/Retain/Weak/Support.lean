module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Absorb the comparison error in the padding step using its strict numerical margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak

open MeasureTheory NonGaussian
open NonGaussian.Relative.Weak (State)
open NonGaussian.Encounter NonGaussian.NearLeg NonGaussian.Threshold
open NonGaussian.Dipole.Label (Far)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J : State}
  {A Z : Finset Site} {δ ε : ℝ}
open NonGaussian.Relative.Weak (small small_pos)
variable {r m : ℕ} {V U : ℝ}

/-- A common upper bound on the coefficient of the off-diagonal
term at all shorter padding steps. -/
def count (m : ℕ) := (4:ℝ)^m * m * m.factorial

theorem count_nonneg (m : ℕ) : 0 ≤ count m := by unfold count; positivity

theorem count_lt (m : ℕ) : count m * small m < 1 := by
  rw [count,small,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (lt_add_one _) (by positivity)) (by positivity)

theorem count_bound {k m : ℕ} (hk : k < m) :
    (4:ℝ)^(k+1) * k * k.factorial ≤ count m := by
  exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) hk)
    (Nat.cast_le.mpr hk.le) (by positivity) (by positivity))
    (Nat.cast_le.mpr (Nat.factorial_le hk.le)) (by positivity) (by positivity)

/-- At fixed order and radius the error is absorbed separately at
each use of a local comparison. -/
structure Safe (ν : ProbabilityMeasure (SpinConfiguration 2)) (m r : ℕ) (V δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  length : (m:ℝ) ≤ δ⁻¹
  pad : count m * (small m * axial ν r + δ) ≤ axial ν r - δ
  pair : δ ≤ axial ν r
  visit : δ ≤ V/2 * axial ν r
  center : δ ≤ V^(m-1) * axial ν r
  auxiliary : δ ≤ V^m * axial ν r

theorem safe (hν : IsFreeBoundaryState betaChi ν) (m r : ℕ) (hv : 0 < V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ ε → Safe ν m r V δ := by
  let a := axial ν r
  have ha : 0 < a := axial_pos hν _
  have hc := count_nonneg m
  have ht := sub_pos.mpr (count_lt m)
  refine ⟨min ((m:ℝ)+1)⁻¹ (min ((1-count m * small m)*a/(count m + 1)) (min a
    (min (V/2*a) (min (V^(m-1)*a) (V^m*a))))),by positivity,?_⟩
  intro δ hδ hd
  simp only [le_min_iff] at hd
  obtain ⟨hl,hp,hq,hv,hx,hy⟩ := hd
  refine ⟨hδ.le,?_,?_,hq,hv,hx,hy⟩
  · have he := inv_anti₀ hδ hl
    rw [inv_inv] at he
    exact (le_add_of_nonneg_right zero_le_one).trans he
  change count m * (small m * a + δ) ≤ a - δ
  linarith only [(le_div_iff₀ (by positivity : 0 < count m + 1)).mp hp]

/-- Choose a common tolerance for all subcells of a bounded scale. -/
theorem uniform (N : ℕ) (P : ℕ → ℝ → Prop)
    (h : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ ε → P i δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ ε → ∀ i ≤ N, P i δ := by
  induction N with
  | zero =>
    obtain ⟨ε,hε,he⟩ := h 0
    refine ⟨ε,hε,?_⟩
    intro δ hd hl i hi
    rw [show i = 0 by omega]
    exact he hd hl
  | succ N ih =>
    obtain ⟨ε,hε,he⟩ := ih
    obtain ⟨u,hu,hv⟩ := h (N+1)
    refine ⟨min ε u,lt_min hε hu,fun {δ} hd hl i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hi|rfl
    · exact he hd (le_min_iff.mp hl).1 i (by omega)
    exact hv hd (le_min_iff.mp hl).2

open NonGaussian.Relative.Weak (pad add_dipole Offset Spaced)
open NonGaussian.NearLeg.Mirror (magnetic)

variable {X Y : List Site} {f : Site → Site} {t : Site} {D : ℕ}

private theorem slack {k : ℕ} (hU : 0 < U) (hδ : 0 ≤ δ) (hk : k < m)
    (hc : count m * (small m * U + δ) ≤ U - δ) :
    ((U+δ)/4)^(k+1) + k * (k.factorial * (U+δ)^k * (small m * U + δ)) ≤
      ((U+δ)/4)^k * (U/2) := by
  have hp := small_pos m
  have he := mul_le_mul_of_nonneg_right (count_bound hk)
    (by positivity : 0 ≤ small m * U + δ)
  have hs := he.trans hc
  rw [div_pow,div_pow,pow_succ, pow_succ (4:ℝ)]
  rw [pow_succ (4:ℝ)] at hs
  field_simp
  linarith only [hs]

theorem pad_lower (hU : 0 < U) (hδ : 0 ≤ δ)
    (hc : count m * (small m * U + δ) ≤ U - δ) (hn : X.Nodup) (hm : X.length ≤ m)
    (hd : ∀ z ∈ X, U/2 ≤ J.pair z (f z))
    (hp : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ U + δ)
    (hq : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair z y ≤ U + δ)
    (hk : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair (f z) (f y) ≤ small m * U + δ) :
    ((U+δ)/4)^X.length ≤ J.read (pad f X) := by
  induction X with
  | nil => simp [pad,J.one]
  | cons x X ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have hi (z : Site) (hz : z ∈ X) := List.mem_cons_of_mem x hz
    have he (z : Site) (hz : z ∈ X) : x ≠ z := fun h => hx (h.symm ▸ hz)
    rw [List.length_cons] at hm ⊢
    have hu := ih hn (by omega) (fun z hz => hd _ (hi z hz))
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hq _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hk _ (hi z hz) _ (hi y hy))
    have hl := mul_le_mul hu (hd x List.mem_cons_self) (by positivity) (J.nonneg _)
    have hv : 0 < U + δ := by positivity
    have hg := add_dipole (J := J) (f := f) (x := x)
      (δ := (small m * U + δ)/(U + δ)) hv.le
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz => by
        rw [div_mul_cancel₀ _ hv.ne']
        exact hk _ List.mem_cons_self _ (hi z hz) (he _ hz))
      (fun z hz => hq _ (hi z hz) _ List.mem_cons_self (he _ hz).symm)
    rw [div_mul_cancel₀ _ hv.ne'] at hg
    exact le_of_add_le_add_right ((slack hU hδ hm hc).trans (hl.trans hg))

theorem Strong.support (h : Strong ν J A δ) (hν : IsFreeBoundaryState betaChi ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length ≤ m) (hx : ∀ z ∈ X, z ∈ A) (hf : ∀ z ∈ X, f z ∈ A)
    (ho : ∀ x ∈ X, Offset r x (f x)) (hd : axial ν (D*r) ≤ small m * axial ν r)
    (hs : Safe ν m r V δ) (hl : ∀ x ∈ X, axial ν r / 2 ≤ J.pair x (f x)) :
    ((axial ν r + δ)/4)^X.length ≤ J.read (pad f X) := by
  have hp (z) (hz : z ∈ X) := List.mem_append_left Y hz
  refine pad_lower (axial_pos hν _) hs.nonneg hs.pad
    (List.nodup_append.mp s.nodup).1 hm hl (fun z hz y hy => ?_)
    (fun z hz y hy he => ?_) (fun z hz y hy he => ?_)
  · exact (h.pair z (hx z hz) _ (hf y hy)).trans
      (add_le_add (magnetic hν (s.inward (hp _ hy) (hp _ hz) (ho _ hy)).symm) le_rfl)
  · exact (h.pair z (hx z hz) y (hx y hy)).trans
      (add_le_add (magnetic hν ((s.apart (hp _ hz) (hp _ hy) he).mono (by omega))) le_rfl)
  exact (h.pair _ (hf z hz) _ (hf y hy)).trans
    (add_le_add ((magnetic hν (s.other (hp _ hz) (hp _ hy)
      (ho z hz).dist.le (ho y hy).dist.le he)).trans hd) le_rfl)

theorem Interior.support (h : Interior ν J A δ) (hν : IsFreeBoundaryState betaChi ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length ≤ m) (hx : ∀ z ∈ X, z ∈ A) (hf : ∀ z ∈ X, f z ∈ A)
    (ho : ∀ x ∈ X, Offset r x (f x)) (hd : axial ν (D*r) ≤ small m * axial ν r)
    (hs : Safe ν m r V δ) :
    ((axial ν r + δ)/4)^X.length ≤ J.read (pad f X) := by
  refine h.toStrong.support hν s hm hx hf ho hd hs (fun z hz => ?_)
  rw [← (ho z hz).value hν]
  exact h.lower z (hx z hz) _ (hf z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak
end
