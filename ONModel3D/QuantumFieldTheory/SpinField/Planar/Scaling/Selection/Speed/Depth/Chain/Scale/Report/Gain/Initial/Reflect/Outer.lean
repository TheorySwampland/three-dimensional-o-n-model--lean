module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Witness
import Mathlib.Tactic.Linarith

/-! On the actual letters discard the rings with too few
reference words. Their charge uses only the full-box likelihood
tail and the union of the individual local failures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference MeasureTheory
open Meet.Reading (project record fiber)
open Recovery.Letter (Word)
open Real (log)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {R : ℕ}

private theorem sum_decide {X : Type} [Fintype X] (f : X → ℝ) {U V : X → Prop}
    (i : DecidablePred U) (j : DecidablePred V) (h : ∀ x, U x ↔ V x) :
    (∑ x ∈ @Finset.filter X U i univ, f x) = ∑ x ∈ @Finset.filter X V j univ, f x := by
  have he : U = V := funext fun x => propext (h x)
  subst V
  rw [Subsingleton.elim i j]

theorem marginal_project (p : Letters A) {W : Finset Site} (h : W ⊆ box R) (y : ↥W → A) :
    marginal (project h) (entries p (box R)) y = entries p W y := by
  refine Eq.trans ?_ (fiber p.toMeasure h y)
  exact sum_decide (entries p (box R)) _ _ (fun _ => Iff.rfl)

private theorem factor {x y u : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : u ≤ Real.log 2) (h : |Real.log (x/y)| ≤ u) : x ≤ 2*y ∧ y ≤ 2*x := by
  constructor
  · exact (div_le_iff₀ hy).mp ((Real.log_le_log_iff (div_pos hx hy) zero_lt_two).mp
      (((le_abs_self _).trans h).trans hu))
  rw [← div_le_iff₀ hx, ← Real.log_le_log_iff (div_pos hy hx) zero_lt_two,
    ← inv_div, Real.log_inv]
  exact ((neg_le_abs _).trans h).trans hu

variable [Nonempty A] {m n r : ℕ} {T : Word A m → ℝ} {u θ δ η E : ℝ}

def faultSet (p q : Letters A) (T : Word A m → ℝ) (θ δ : ℝ) (I : Finset Site) :
    Set (Word A R) :=
  ⋃ i ∈ I, fault p q T θ δ i

omit [Fintype A] [MeasurableSingletonClass A] in
theorem outside_faultSet {x : Word A R} (h : x ∉ faultSet p q T θ δ (box n)) :
    Within p q m n θ x ∧ |signedSum T n x| ≤ ((box n).card : ℝ) * δ := by
  have ht (i : Site) (hi : i ∈ box n) : |logAt p q m x i| ≤ θ ∧ |T (slice i m x)| ≤ δ := by
    have h₀ : x ∉ fault p q T θ δ i := fun hh => h (Set.mem_iUnion₂.mpr ⟨i, hi, hh⟩)
    exact ⟨le_of_not_gt (fun he => h₀ (Or.inl he)), le_of_not_gt (fun he => h₀ (Or.inr he))⟩
  refine ⟨fun i hi => (ht i hi).1, ?_⟩
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ δ fun i hi => (ht i hi).2).trans_eq ?_)
  rw [nsmul_eq_mul]

theorem Signed.outer (h : Signed p q m r n R 4 θ (signedSum T n) η E)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x) (hu : u ≤ Real.log 2) :
    ∃ (O N : Set (Word A R)),
      (∀ x z, project (S := box R \ box r) sdiff_subset x = project sdiff_subset z →
        (x ∈ O ↔ z ∈ O)) ∧
      both p q (box R) O ≤ 4 * ((record p q (box R)).mass u +
        both p q (box R) (faultSet p q T θ δ (box n))) ∧
      both p q (box R) N ≤ 6 * E ∧
      ∀ x ∉ O, x ∉ N → Within p q m n θ x →
        Reliable (entries p (box R) x) (entries q (box R) x) (signedSum T n x)
          (u + ((box n).card : ℝ) * δ + η) := by
  let W := box R \ box r
  have hw : W ⊆ box R := sdiff_subset
  let L (x : Word A R) := log (entries p (box R) x / entries q (box R) x)
  let U := {x | u < |L x|}
  let V : Set (Word A R) := faultSet p q T θ δ (box n)
  let H (x : Word A R) := x ∉ U ∪ V
  have hm (b : Letters A) (hb : ∀ S x, 0 < entries b S x) (y : ↥W → A) :
      0 < marginal (project hw) (entries b (box R)) y := by
    rw [marginal_project]
    exact hb _ _
  have hs (x : Word A R) (hx : H x) :
      Within p q m n θ x ∧ |L x - signedSum T n x| ≤ u + ((box n).card : ℝ) * δ := by
    have h₁ : |L x| ≤ u := le_of_not_gt fun he => hx (Or.inl he)
    obtain ⟨h₂, h₃⟩ := outside_faultSet (p := p) (q := q) (n := n) (T := T)
      (θ := θ) (δ := δ) (x := x) (fun he => hx (Or.inr he))
    exact ⟨h₂, (abs_sub _ _).trans (add_le_add h₁ h₃)⟩
  obtain ⟨O, N, hO, hN, hr⟩ := Guarded.reliable (S := signedSum T n) h
    (fun x => (hp _ x).le) (fun x => (hq _ x).le) (hm _ hp) (hm _ hq) hs
    (fun x hx => factor (hp _ x) (hq _ x) hu (le_of_not_gt fun he => hx (Or.inl he)))
  refine ⟨project hw ⁻¹' O, N, fun x z he => ?_, ?_, ?_, fun x ho hn hx => hr x hx ho hn⟩
  · exact iff_of_eq (congrArg (· ∈ O) he)
  · rw [both_eq]
    refine le_trans (le_of_eq ?_) (hO.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    · exact sum_decide _ _ _ fun _ => Iff.rfl
    have h₁ := (both_union p q U V).trans (add_le_add (both_log p q u) le_rfl)
    rw [both_eq] at h₁
    exact le_trans (le_of_eq (sum_decide _ _ _ fun _ => not_not)) h₁
  rw [both_eq]
  exact hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
