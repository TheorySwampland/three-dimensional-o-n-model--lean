module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Contact
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.Positivity

/-! One mesh budget per layer suffices for the entire signed sum.
A child history can change its register, provided the past count is
unchanged and only the newly attached sites are added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset
open Shield.Frontier.Letter
open Real (exp)
open scoped Classical

/-- Signed sums on the actual contact graph. Both sides of the
comparison share the same terminal value. -/
inductive Layer {X : Type} (B : ℝ) (L n : ℕ) (v : ℕ → ℝ) :
    ℕ → Register X → ℝ → ℝ → Prop
  | done {R : Register X} {x : ℝ} (hx : |x| ≤ B) : Layer B L n v n R x x
  | step {j : ℕ} {R : Register X} {G : Mesh X} {I : Type}
      {S : Finset I} {U : I → Finset X} {w : I → ℝ} {m : I → ℕ}
      {x : ℝ} {f g : Finset I → ℝ} {T : Finset I → Register X}
      (hj : j < n) (hc : G.Capacity L) (hw : ∀ i, 0 ≤ w i)
      (hm : ∀ i ∈ S, (U i).card ≤ m i)
      (hb : ∀ a, ∑ i ∈ S with a ∈ U i, w i * exp (2*(m i:ℝ)) ≤ v j)
      (hx : x = ∑ V ∈ S.powerset with Attached (G.neighbors S U) (G.hits S U (R.current j)) V,
        (∏ i ∈ V, w i) * f V)
      (past : ∀ V ∈ S.powerset, (T V).count n j ≤ R.count n j)
      (added : ∀ V ∈ S.powerset, ((T V).added j).card ≤ ∑ i ∈ V, m i)
      (rest : ∀ V ∈ S.powerset, Attached (G.neighbors S U) (G.hits S U (R.current j)) V →
        Layer B L n v (j+1) (T V) (f V) (g V)) :
      Layer B L n v j R x (g ∅)

variable {X : Type} {R : Register X} {B y x z : ℝ} {L n j k : ℕ} {v : ℕ → ℝ}

def remaining (L : ℕ) (y : ℝ) (v : ℕ → ℝ) (j n : ℕ) :=
  ∑ a ∈ Ico j n, (L:ℝ)*(y*v a)

theorem Layer.stopped (h : Layer B L n v j R x z) (hv : ∀ a, 0 ≤ v a) (hy : 0 ≤ y)
    (ht : remaining L y v j n ≤ 1) (hk : R.count n j ≤ k) :
    Stopped B y k (remaining L y v j n) x z := by
  induction h generalizing k with
  | done hx =>
    simp only [remaining,Ico_self,sum_empty]
    exact .terminal hx
  | @step j R G I S U w m x f g T hj hc hw hm hb hx past added _ ih =>
    have he : remaining L y v j n = L*(y*v j) + remaining L y v (j+1) n :=
      sum_eq_sum_Ico_succ_bot hj _
    rw [he] at ht ⊢
    have hv' := mul_nonneg hy (hv j)
    have hr := mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hv'
    have ht' := (le_add_of_nonneg_left hr).trans ht
    have hl : (L:ℝ)*(y*v j) ≤ 1 :=
      (le_add_of_nonneg_right (sum_nonneg fun i _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hy (hv i)))).trans ht
    have ha := G.anchored (S := S) (U := U) (m := m) (w := fun i => y*w i)
      R hj hc hv' hl hm (fun a => by
        simpa only [mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (hb a) hy)
    have ha' : Anchored S (G.hits S U (R.current j)) (G.neighbors S U)
        (fun i => y*w i) m (y*v j) (L*(y*v j)*k) :=
      { ha with initial := ha.initial.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hr) }
    refine .next (g := g) hw ha' ht' hx fun V hV hA => ih V hV hA ht' ?_
    exact ((T V).next n j hj).trans (Nat.add_le_add ((past V hV).trans hk) (added V hV))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
