module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Coin

/-! A fixed positive background law supplies a floor for every
letter. Mixing it in does not affect the independent sine marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open UniqueCFT.Report (Law)

variable {A B : Type} [Fintype A] [Fintype B]

def mark (j : Fin 2) (w : A × Bits) : ℝ := sign (w.2 j)

omit [Fintype A] in
theorem abs_mark (j : Fin 2) (w : A × Bits) : |mark j w| = 1 := abs_sign _

theorem distance_pair (p q : Law A) (r s : Law B) :
    ∑ w, |(p.pair r).mass w - (q.pair s).mass w| ≤
      (∑ a, |p.mass a - q.mass a|) + ∑ b, |r.mass b - s.mass b| := by
  rw [Fintype.sum_prod_type]
  have h (a : A) (b : B) :
      |(p.pair r).mass (a,b) - (q.pair s).mass (a,b)| ≤
        |p.mass a - q.mass a| * r.mass b + q.mass a * |r.mass b - s.mass b| := by
    refine (abs_sub_le _ (q.mass a * r.mass b) _).trans_eq ?_
    simp only [Law.pair,← sub_mul,← mul_sub,abs_mul,abs_of_pos (r.positive b),
      abs_of_pos (q.positive a)]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b).trans_eq ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,r.total,mul_one,← Finset.sum_mul,
    q.total,one_mul]

namespace Gain

variable (e : Gain) (b : Law A)

def mix (p : Law A) : Law A where
  mass a := (1 - e.val) * p.mass a + e.val * b.mass a
  positive a := add_pos (mul_pos (by linarith only [e.lt]) (p.positive a))
    (mul_pos e.pos (b.positive a))
  total := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.total,b.total]
    ring

theorem mix_near (p : Law A) :
    ∑ a, |(e.mix b p).mass a - p.mass a| ≤ 2 * e.val := by
  have h (a : A) : |(e.mix b p).mass a - p.mass a| ≤ e.val * (b.mass a + p.mass a) := by
    rw [show (e.mix b p).mass a - p.mass a = e.val * (b.mass a - p.mass a) by
      simp only [mix]; ring,abs_mul,abs_of_pos e.pos]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq (by
      rw [abs_of_pos (b.positive a),abs_of_pos (p.positive a)])) e.pos.le
  refine (Finset.sum_le_sum (fun a _ => h a)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,b.total,p.total,one_add_one_eq_two,mul_comm]

def response (p : Law A) (t : ℝ) (u : Fin 2 → ℝ) :=
  (e.mix b p).pair (e.law t u)

theorem response_mean (p : Law A) (t : ℝ) (u : Fin 2 → ℝ) (j : Fin 2) :
    (e.response b p t u).mean (mark j) = e.val * Real.sin (t * u j) := by
  rw [response,Law.pair_mean]
  simp only [mark,mean,Law.mean_const]

theorem response_near (p : Law A) (t : ℝ) (u : Fin 2 → ℝ) :
    ∑ w, |(e.response b p t u).mass w - (p.pair (e.law 0 0)).mass w| ≤ 4 * e.val := by
  refine (distance_pair _ _ _ _).trans ((add_le_add (e.mix_near b p) (e.near t u)).trans_eq ?_)
  ring

theorem response_lower :
    ∃ a : ℝ, 0 < a ∧ ∀ p t u w, a ≤ (e.response b p t u).mass w := by
  have := b.nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ b.mass Finset.univ_nonempty
  refine ⟨e.val * b.mass k * (1/16),mul_pos (mul_pos e.pos (b.positive _)) (by norm_num),?_⟩
  rintro p t u ⟨x,w⟩
  have h : e.val * b.mass k ≤ (e.mix b p).mass x :=
    (mul_le_mul_of_nonneg_left (hk x (Finset.mem_univ _)) e.pos.le).trans
      (le_add_of_nonneg_left (mul_nonneg (by linarith only [e.lt]) (p.positive x).le))
  exact mul_le_mul h (e.lower t u w) (by norm_num) ((e.mix b p).positive x).le

theorem response_continuous {E : Type} [TopologicalSpace E] {T : E → Law A}
    {f : E → Fin 2 → ℝ} (hT : ∀ a, Continuous fun x => (T x).mass a)
    (hf : Continuous f) (t : ℝ) (w : A × Bits) :
    Continuous fun x => (e.response b (T x) t (f x)).mass w :=
  ((continuous_const.mul (hT w.1)).add continuous_const).mul ((e.continuous t w.2).comp hf)

theorem response_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → Law A} {f : E → Fin 2 → ℝ} {x : E}
    (hT : ∀ a, AnalyticAt ℝ (fun y => (T y).mass a) x)
    (hf : AnalyticAt ℝ f x) (t : ℝ) (w : A × Bits) :
    AnalyticAt ℝ (fun y => (e.response b (T y) t (f y)).mass w) x :=
  ((analyticAt_const.mul (hT w.1)).add analyticAt_const).mul ((e.analytic t w.2 _).comp hf)

end Gain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
