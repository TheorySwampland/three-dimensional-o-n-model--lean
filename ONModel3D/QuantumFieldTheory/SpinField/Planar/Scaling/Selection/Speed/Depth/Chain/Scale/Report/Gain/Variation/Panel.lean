module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Panel
import Mathlib.Tactic.Positivity

/-! The same finite output box can serve again as input to the
next reverse step. Only the auxiliary fine box has to grow by
the block factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open UniqueCFT.Report Reference
open Meet.Reading (record positive project)
open Meet.Clipping (direct)
open Meet.Taylor (direction kernel loss table)
open Meet.Coefficient (feedback)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {S V : Finset Site} {p q : Letters A}
    {r d M κ : ℝ} {k J a n : ℕ}

def predict (hq : ∀ V x, 0 < entries q V x) (h : S ⊆ V)
    (hK : K.support S ⊆ V) (f : (↥S → A) → ℝ) (y : ↥S → A) :=
  ((table q hq V).posterior (kernel hK) y).mean (fun x => f (project h x))

def variation (p : Letters A) (hq : ∀ V x, 0 < entries q V x) (h : S ⊆ V)
    (hK : K.support S ⊆ V) (f : (↥S → A) → ℝ) :=
  feedback (table q hq V) (kernel hK) (direction p q V) (fun x => f (project h x))

theorem predict_bound (hq : ∀ V x, 0 < entries q V x) (h : S ⊆ V)
    (hK : K.support S ⊆ V) {f : (↥S → A) → ℝ} (hf : ∀ x, |f x| ≤ M) (y : ↥S → A) :
    |predict hq h hK f y| ≤ M :=
  Law.abs_mean_bound _ fun _ => hf _

theorem predict_moment (hq : ∀ V x, 0 < entries q V x) (h : S ⊆ V)
    (hK : K.support S ⊆ V) {q' : Letters A} (hq' : ∀ V x, 0 < entries q' V x)
    (hs : K.push q = q') {f : (↥S → A) → ℝ} (hr : 1 ≤ r)
    (hf : (table q hq S).mean (fun x => |f x|^r) ≤ 2) :
    (table q' hq' S).mean (fun y => |predict hq h hK f y|^r) ≤ 2 := by
  subst q'
  rw [← table_bind hq hq' hK]
  exact (post_rpow _ _ (fun x => f (project h x)) hr).trans ((rpow_lift hq h f r).trans_le hf)

theorem table_sub (hp : ∀ V x, 0 < entries p V x) (hq : ∀ V x, 0 < entries q V x)
    (S : Finset Site) (f : (↥S → A) → ℝ) :
    (table p hp S).mean f - (table q hq S).mean f = direct (record p q S) f := by
  simp only [direct,record,Law.mean,table,sub_mul,Finset.sum_sub_distrib]

theorem box_moment (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ)
    (hJ : 0 < J) (ha : distance (2*J) a p q ≤ d) (n : ℕ) :
    Meet.Taylor.moment (table q (positive hq hκ) (box n)) (direction p q (box n)) (2*J) ≤
      2 * (loss κ (box n) * ((1+(n:ℝ))^a * d)) ^ (2*J) := by
  refine (Meet.Taylor.mixture hκ hp hq (box n) (2*J)).trans ?_
  rw [mul_pow (loss _ _),← mul_assoc]
  refine mul_le_mul_of_nonneg_left ((moment_le (show 0 < 2*J by omega) a p q n).trans ?_)
    (mul_nonneg zero_le_two (pow_nonneg (Meet.Taylor.loss_nonneg _ _) _))
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (distance_nonneg _ _ _ _))
    (mul_le_mul_of_nonneg_left ha (by positivity)) _

private theorem push_sub (hp : ∀ V x, 0 < entries p V x) (hq : ∀ V x, 0 < entries q V x)
    (hK : K.support S ⊆ V) (g : (↥S → A) → ℝ) :
    ((table p hp V).bind (kernel hK)).mean g -
      ((table q hq V).bind (kernel hK)).mean g = direct (record (K.push p) (K.push q) S) g := by
  rw [Meet.Taylor.push_mean,Meet.Taylor.push_mean]
  simp only [direct,record,sub_mul,Finset.sum_sub_distrib]

theorem step (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ)
    (hr : (k:ℝ).HolderConjugate r) (hJ : k ≤ J) (hd : 0 < d)
    (ha : distance (2*J) a p q ≤ d)
    (h : S ⊆ box n) (hK : K.support S ⊆ box n) {f : (↥S → A) → ℝ}
    (hf : (table q (positive hq hκ) S).mean (fun x => |f x|^r) ≤ 2)
    (hb : ∀ x, |f x| ≤ M) :
    let g := predict (positive hq hκ) h hK f
    let z := loss κ (box n) * ((1+(n:ℝ))^a * d)
    |direct (record p q S) f - direct (record (K.push p) (K.push q) S) g -
      variation p (positive hq hκ) h hK f| ≤ 120*z^2 + 12*M*z^(2*J) := by
  intro g z
  have hk : 1 < k := by exact_mod_cast hr.lt
  have hz : 0 < z := by unfold z loss; positivity
  have he := reverse (table p (positive hp hκ) (box n)) (table q (positive hq hκ) (box n))
    (kernel hK) (fun x => f (project h x)) hr hJ hz
    (box_moment hκ hp hq (by omega) ha n)
    ((rpow_lift (positive hq hκ) h f r).trans_le hf) (fun x => hb (project h x))
  dsimp only at he
  rw [table_sub] at he
  erw [direct_lift p q h f,push_sub (positive hp hκ) (positive hq hκ) hK g] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
end
