module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Reveal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An exceptional event may be pulled through a finite view or through an added conditional letter. Count the large transitions of a history separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Meet.Sparse
open scoped Classical

variable {P D : Pair} {Y A : Type} {u : P.Ω → Y} {f : D.Ω → Y}

def risk (P : Pair) (E : P.Ω → Prop) : ℝ :=
  ∑ x ∈ P.atoms with E x, (P.p x + P.q x)

theorem risk_mono {E B : P.Ω → Prop} (h : ∀ x ∈ P.atoms, E x → B x) :
    risk P E ≤ risk P B := by
  refine sum_le_sum_of_subset_of_nonneg (fun _ hx => ?_) (fun x hx _ => ?_)
  · obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,h _ hx he⟩
  exact add_nonneg (P.left x (mem_filter.mp hx).1) (P.right x (mem_filter.mp hx).1)

theorem risk_union {E B G : P.Ω → Prop} (h : ∀ x ∈ P.atoms, E x → B x ∨ G x) :
    risk P E ≤ risk P B + risk P G := by
  simp only [risk,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have hp := add_nonneg (P.left x hx) (P.right x hx)
  by_cases he : E x
  · rw [ite_eq_left he]
    rcases h x hx he with hb|hg
    · rw [ite_eq_left hb]
      exact le_add_of_nonneg_right (by split <;> first | exact hp | exact le_rfl)
    rw [ite_eq_left hg]
    exact le_add_of_nonneg_left (by split <;> first | exact hp | exact le_rfl)
  rw [ite_eq_right he]
  exact add_nonneg (by split <;> first | exact hp | exact le_rfl)
    (by split <;> first | exact hp | exact le_rfl)

theorem Realizes.risk_eq (h : Realizes P D u f) (B : Y → Prop) :
    risk P (fun x => B (u x)) = risk D (fun z => B (f z)) := by
  let g (y : Y) : ℝ := if B y then 1 else 0
  unfold risk
  rw [sum_add_distrib,sum_add_distrib]
  simpa only [sum_filter,g,mul_ite,mul_one,mul_zero] using congrArg₂ (· + ·) (h.left g) (h.right g)

theorem risk_first [Fintype A] (p q : Row P.atoms A) (E : P.Ω → Prop) :
    risk (extend P p q) (fun z => E z.1) = risk P E := by
  have h : Realizes (extend P p q) P Prod.fst id := by
    refine ⟨fun z hz => mem_image_of_mem id (mem_product.mp hz).1,?_,?_⟩
    · intro g
      change (∑ z ∈ P.atoms ×ˢ (univ : Finset A), P.p z.1 * p.prob z * g z.1) = _
      rw [sum_product]
      refine sum_congr rfl fun x hx => ?_
      dsimp only [id_eq]
      rw [← sum_mul,← mul_sum,p.total x hx,mul_one]
    intro g
    change (∑ z ∈ P.atoms ×ˢ (univ : Finset A), P.q z.1 * q.prob z * g z.1) = _
    rw [sum_product]
    refine sum_congr rfl fun x hx => ?_
    dsimp only [id_eq]
    rw [← sum_mul,← mul_sum,q.total x hx,mul_one]
  exact h.risk_eq E

def strike (B : Prop) : ℕ := if ¬ B then 1 else 0

def strikes (H : History) (u : ℝ) (x : H.law.Ω) :=
  ∑ i ∈ range H.length, strike ((H.step i).good u x)

theorem strikes_eq (H : History) (u : ℝ) (x : H.law.Ω) :
    strikes H u x = ((range H.length).filter fun i => ¬ (H.step i).good u x).card :=
  by simp only [strikes,strike,sum_boole,Nat.cast_id]

theorem strikes_append [Fintype A] (H : History) (p q : Row H.law.atoms A)
    (T : Transition (extend H.law p q)) (u : ℝ) (x : H.law.Ω × A) :
    strikes (append H p q T) u x = strikes H u x.1 + strike (T.good u x) := by
  change (∑ i ∈ range (H.length+1), strike ((stages H p q T i).good u x)) = _
  rw [sum_range_succ,show stages H p q T H.length = T from ite_eq_right (lt_irrefl _)]
  refine congrArg (· + strike (T.good u x)) (sum_congr rfl fun i hi => ?_)
  rw [stages,ite_eq_left (mem_range.mp hi)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
