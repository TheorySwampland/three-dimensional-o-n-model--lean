module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Suffix

/-! Append a single conditional observation to two path laws. The screening cost is the mean error of the two new local rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Meet.Sparse
open scoped Classical

variable {X A : Type} {P : Pair} {ε : ℝ}

structure Row (S : Finset X) (A : Type) [Fintype A] where
  prob : X × A → ℝ
  positive : ∀ x ∈ S, ∀ a, 0 < prob (x,a)
  total : ∀ x ∈ S, ∑ a, prob (x,a) = 1

variable [Fintype A]

abbrev extend (P : Pair) (p q : Row P.atoms A) : Pair where
  Ω := P.Ω × A
  atoms := P.atoms ×ˢ univ
  p z := P.p z.1 * p.prob z
  q z := P.q z.1 * q.prob z
  left _ hz := mul_nonneg (P.left _ (mem_product.mp hz).1)
    (p.positive _ (mem_product.mp hz).1 _).le
  right _ hz := mul_nonneg (P.right _ (mem_product.mp hz).1)
    (q.positive _ (mem_product.mp hz).1 _).le

def retain (p q : Row P.atoms A) (r : Marginal P) : Marginal (extend P p q) where
  data := r.data
  read z := r.read z.1
  maps _ hz := r.maps _ (mem_product.mp hz).1
  law y hy := by
    change (∑ z ∈ P.atoms ×ˢ (univ : Finset A) with r.read z.1 = y,
      (P.p z.1 * p.prob z + P.q z.1 * q.prob z)) = _
    rw [sum_add_distrib,sum_last p.total r.read y P.p,sum_last q.total r.read y P.q,← sum_add_distrib]
    exact r.law _ hy

variable (H : History) (p q : Row H.law.atoms A)
    (T : Transition (extend H.law p q))

def stages (i : ℕ) : Transition (extend H.law p q) :=
  if i < H.length then
    ⟨retain p q (H.step i).joint,retain p q (H.step i).prior⟩
  else T

abbrev append : History where
  law := extend H.law p q
  length := H.length+1
  step := stages H p q T
  left := prolong H.length H.left p.prob
  right := prolong H.length H.right q.prob
  l_nonneg i _ x hx := by
    unfold prolong
    split
    · exact H.l_nonneg i ‹_› _ (mem_product.mp hx).1
    exact (p.positive _ (mem_product.mp hx).1 _).le
  r_nonneg i _ x hx := by
    unfold prolong
    split
    · exact H.r_nonneg i ‹_› _ (mem_product.mp hx).1
    exact (q.positive _ (mem_product.mp hx).1 _).le
  l_path := funext fun x => by
    change H.law.p x.1 * p.prob x = _
    rw [H.l_path,path_complete]
  r_path := funext fun x => by
    change H.law.q x.1 * q.prob x = _
    rw [H.r_path,path_complete]

private theorem left_rows :
    (fun i => (stages H p q T i).left) = prolong H.length (fun i => (H.step i).left) T.left := by
  funext i x
  by_cases hi : i < H.length
  · rw [stages,ite_eq_left hi,prolong,ite_eq_left hi]
    rfl
  rw [stages,ite_eq_right hi,prolong,ite_eq_right hi]

private theorem right_rows :
    (fun i => (stages H p q T i).right) = prolong H.length (fun i => (H.step i).right) T.right := by
  funext i x
  by_cases hi : i < H.length
  · rw [stages,ite_eq_left hi,prolong,ite_eq_left hi]
    rfl
  rw [stages,ite_eq_right hi,prolong,ite_eq_right hi]

theorem append_shield (hs : H.Shield ε)
    (hl : ∀ x ∈ H.law.atoms, ∑ a, T.left (x,a) = 1)
    (hr : ∀ x ∈ H.law.atoms, ∑ a, T.right (x,a) = 1)
    (he : ∑ x ∈ H.law.atoms, H.law.p x * ∑ a, |p.prob (x,a) - T.left (x,a)| ≤ ε)
    (hf : ∑ x ∈ H.law.atoms, H.law.q x * ∑ a, |q.prob (x,a) - T.right (x,a)| ≤ ε) :
    (append H p q T).Shield ε := by
  intro i hi
  change i < H.length + 1 at hi
  change Switch _ _ (fun j => (stages H p q T j).left) _ _ _ ∧
    Switch _ _ (fun j => (stages H p q T j).right) _ _ _
  rw [left_rows,right_rows]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
  · exact ⟨earlier_switch h (hs i h).1 p.prob T.left hl,
      earlier_switch h (hs i h).2 q.prob T.right hr⟩
  subst i
  rw [H.l_path] at he
  rw [H.r_path] at hf
  exact ⟨final_switch H.left _ p.prob T.left he,final_switch H.right _ q.prob T.right hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
