module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite combinations of the heights on a set of sites by conductances, sums
and inverses. They are positive for positive heights, monotone, local and
measurable, and they change at most by the square of the largest ratio of the
heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

/-- Functions of two arrays built from conductances and heights on S by sums
and inverses. The label tells whether they increase or decrease. -/
inductive Shape (β : ℝ) (S : Set Site) : Bool → ((Site → ℝ) → (Site → ℝ) → ℝ) → Prop
  | first {z : Site} : z ∈ S → Shape β S true fun x _ => x z
  | second {z : Site} : z ∈ S → Shape β S true fun _ y => y z
  | wire {u v : Site} : u ∈ S → v ∈ S → Shape β S true fun x y => conduct β x y u v
  | sum {b : Bool} {ι : Type} {s : Finset ι} {f : ι → (Site → ℝ) → (Site → ℝ) → ℝ} :
      s.Nonempty → (∀ i ∈ s, Shape β S b (f i)) → Shape β S b fun x y => ∑ i ∈ s, f i x y
  | inv {b : Bool} {f : (Site → ℝ) → (Site → ℝ) → ℝ} :
      Shape β S b f → Shape β S (!b) fun x y => (f x y)⁻¹

namespace Shape

variable {β : ℝ} {S T : Set Site} {b : Bool} {f g : (Site → ℝ) → (Site → ℝ) → ℝ}
  {x y x' y' : Site → ℝ}

theorem mono (h : Shape β S b f) (hST : S ⊆ T) : Shape β T b f := by
  induction h with
  | first hz => exact .first (hST hz)
  | second hz => exact .second (hST hz)
  | wire hu hv => exact .wire (hST hu) (hST hv)
  | sum hs _ ih => exact .sum hs ih
  | inv _ ih => exact .inv ih

theorem add (hf : Shape β S b f) (hg : Shape β S b g) :
    Shape β S b fun x y => f x y + g x y := by
  have h := Shape.sum (β := β) (S := S) (b := b) (s := (Finset.univ : Finset Bool))
    (f := fun i => if i then f else g) Finset.univ_nonempty fun i _ => by
      cases i
      · exact hg
      · exact hf
  simpa using h

theorem pos (h : Shape β S b f) (hβ : 0 < β) (hx : ∀ z ∈ S, 0 < x z) (hy : ∀ z ∈ S, 0 < y z) :
    0 < f x y := by
  induction h with
  | first hz => exact hx _ hz
  | second hz => exact hy _ hz
  | wire hu hv => exact mul_pos hβ (add_pos (mul_pos (hy _ hu) (hx _ hv))
      (mul_pos (hy _ hv) (hx _ hu)))
  | sum hs _ ih => exact Finset.sum_pos ih hs
  | inv _ ih => exact inv_pos.mpr ih

theorem congr (h : Shape β S b f) (hx : ∀ z ∈ S, x z = x' z) (hy : ∀ z ∈ S, y z = y' z) :
    f x y = f x' y' := by
  induction h with
  | first hz => exact hx _ hz
  | second hz => exact hy _ hz
  | wire hu hv => simp only [conduct, hx _ hu, hx _ hv, hy _ hu, hy _ hv]
  | sum _ _ ih => exact Finset.sum_congr rfl ih
  | inv _ ih => exact congrArg _ ih

theorem measurable (h : Shape β S b f) {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Site → ℝ}
    (hX : ∀ z ∈ S, Measurable fun ω => X ω z) (hY : ∀ z ∈ S, Measurable fun ω => Y ω z) :
    Measurable fun ω => f (X ω) (Y ω) := by
  induction h with
  | first hz => exact hX _ hz
  | second hz => exact hY _ hz
  | wire hu hv => exact (((hY _ hu).mul (hX _ hv)).add ((hY _ hv).mul (hX _ hu))).const_mul β
  | sum _ _ ih => exact Finset.measurable_sum _ ih
  | inv _ ih => exact ih.inv

/-- The order of two values under the label. -/
def Below (b : Bool) (r v w : ℝ) : Prop :=
  if b then v ≤ w ∧ w ≤ r ^ 2 * v else w ≤ v ∧ v ≤ r ^ 2 * w

/-- Larger heights, at most by a factor r, change every combination in the
direction of its label, at most by the factor r ^ 2. -/
theorem compare (h : Shape β S b f) (hβ : 0 < β) {r : ℝ} (hr : 1 ≤ r)
    (hx : ∀ z ∈ S, 0 < x z) (hy : ∀ z ∈ S, 0 < y z)
    (hx' : ∀ z ∈ S, x z ≤ x' z ∧ x' z ≤ r * x z) (hy' : ∀ z ∈ S, y z ≤ y' z ∧ y' z ≤ r * y z) :
    Below b r (f x y) (f x' y') := by
  have hr2 : r ≤ r ^ 2 := by nlinarith only [hr]
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpx (z) (hz : z ∈ S) : 0 < x' z := (hx z hz).trans_le (hx' z hz).1
  have hpy (z) (hz : z ∈ S) : 0 < y' z := (hy z hz).trans_le (hy' z hz).1
  have hp {u v : Site} (hu : u ∈ S) (hv : v ∈ S) : y u * x v ≤ y' u * x' v ∧
      y' u * x' v ≤ r ^ 2 * (y u * x v) := by
    refine ⟨mul_le_mul (hy' u hu).1 (hx' v hv).1 (hx v hv).le (hpy u hu).le, ?_⟩
    refine (mul_le_mul (hy' u hu).2 (hx' v hv).2 (hpx v hv).le
      (mul_nonneg hr0.le (hy u hu).le)).trans_eq (by ring)
  induction h with
  | first hz => exact ⟨(hx' _ hz).1, (hx' _ hz).2.trans (mul_le_mul_of_nonneg_right hr2 (hx _ hz).le)⟩
  | second hz => exact ⟨(hy' _ hz).1, (hy' _ hz).2.trans (mul_le_mul_of_nonneg_right hr2 (hy _ hz).le)⟩
  | wire hu hv =>
    refine ⟨mul_le_mul_of_nonneg_left (add_le_add (hp hu hv).1 (hp hv hu).1) hβ.le, ?_⟩
    refine (mul_le_mul_of_nonneg_left (add_le_add (hp hu hv).2 (hp hv hu).2) hβ.le).trans_eq ?_
    simp only [conduct]
    ring
  | @sum b _ s _ _ _ ih =>
    cases b
    · refine ⟨Finset.sum_le_sum fun i hi => (ih i hi).1, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => (ih i hi).2
    · refine ⟨Finset.sum_le_sum fun i hi => (ih i hi).1, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => (ih i hi).2
  | @inv b f hf ih =>
    have h0 := hf.pos hβ hx hy
    have h1 := hf.pos hβ hpx hpy
    have h2 : 0 < r ^ 2 := by positivity
    have key {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (h : w ≤ r ^ 2 * v) : v⁻¹ ≤ r ^ 2 * w⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hw, inv_mul_le_iff₀ hv]
      linarith only [h]
    cases b
    · exact ⟨inv_anti₀ h1 ih.1, key h1 h0 ih.2⟩
    · exact ⟨inv_anti₀ h0 ih.1, key h0 h1 ih.2⟩

end Shape

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
