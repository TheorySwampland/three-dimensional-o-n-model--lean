module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rotate
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Several orthogonal planes turned together are bounded by one plane,
continuity/charge-sum.md, lines 7–51. Monomials are dominated by an aligned
exponential. Its iterated pairings only see the plane spanned by the source
and its turn, and the largest value is read on the dense set of monomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram Filter
open scoped ComplexConjugate InnerProductSpace NNReal

variable {N : ℕ+} {B : Type*} [Fintype B] {β : ℝ} {V : C(B → Spin N, ℝ)}

theorem motion_positive (hβ : 0 ≤ β) (T : Turn N) (V : C(B → Spin N, ℝ)) (t : ℝ) :
    Positive (prior B N) (motion β T V t) := by
  have h : Positive (prior B N) (op (prior B N) (transfer V (expKernel
      (gram (wave β (fun _ : B => T) fun _ => ((t : ℝ) : ℂ))
        (wave β (fun _ : B => T) fun _ => ((t : ℝ) : ℂ)))))) :=
    transfer_positive V (hermitian_gram _) (positive_gram _)
  rw [gram_wave_real hβ (fun _ : B => T) fun _ => t] at h
  exact h

namespace Pairing

variable (p : Pairing N)

theorem exp_generator : NormedSpace.exp (∑ e, p.generator (B := B) e) = wavefront B p.source := by
  ext s
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (∑ e, p.generator (B := B) e)).mapL
    (ContinuousMap.evalCLM ℂ s)
  have h4 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((∑ e, p.generator (B := B) e) s)
  rw [← Complex.exp_eq_exp_ℂ] at h4
  refine (h2.unique h4).trans ?_
  change _ = ((Real.exp (∑ x, ⟪p.source, (s x).val⟫_ℝ) : ℝ) : ℂ)
  rw [Complex.ofReal_exp, Complex.ofReal_sum, ContinuousMap.sum_apply, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun x _ => p.sum_coordinate (s x).val

theorem wavefront_mem : wavefront B p.source ∈ cone (p.generator (B := B)) := by
  rw [← p.exp_generator]
  exact exp_mem_cone ((cone _).sum_mem fun e _ => mem_cone _ e)

theorem motion_pow_mem (hβ : 0 ≤ β) (hV : complexPotential V ∈ cone (p.generator (B := B)))
    (t : ℝ) (n : ℕ) {f : C(B → Spin N, ℂ)} (hf : f ∈ cone (p.generator (B := B))) :
    ((motion β p.turn V t)^n) f ∈ cone (p.generator (B := B)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact p.op_mem (p.transfer_mem hβ (fun _ => t) hV) ih

/-- A monomial grows at most like the aligned exponential. -/
theorem monomial_moment_le (hβ : 0 ≤ β) (hV : complexPotential V ∈ cone (p.generator (B := B)))
    (t : ℝ) {m : C(B → Spin N, ℂ)} (hm : m ∈ Submonoid.closure (Set.range (p.generator (B := B)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, moment (prior B N) (motion β p.turn V t) m n ≤
      C * moment (prior B N) (motion β p.turn V t) (wavefront B p.source) n := by
  obtain ⟨r, hr, h⟩ := exists_exp_sub_mem hm
  rw [p.exp_generator] at h
  refine ⟨(r^2)⁻¹, by positivity, fun n => ?_⟩
  let A := (motion β p.turn V t)^n
  let F := wavefront B p.source
  have hF : F ∈ cone p.generator := p.wavefront_mem
  have hmc : m ∈ cone (p.generator (B := B)) := Subalgebra.le_topologicalClosure _ (by
    rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, Algebra.adjoin_eq_span]
    exact Submodule.subset_span hm)
  have h1 := p.dot_mem_nonneg h (p.motion_pow_mem hβ hV t n hF)
  have h2 := p.dot_mem_nonneg (smul_mem_cone hmc hr.le) (p.motion_pow_mem hβ hV t n h)
  change 0 ≤ (dot (prior B N) (F - (r : ℂ) • m) (A F)).re at h1
  change 0 ≤ (dot (prior B N) ((r : ℂ) • m) (A (F - (r : ℂ) • m))).re at h2
  have e1 : dot (prior B N) (F - (r : ℂ) • m) (A F) =
      dot (prior B N) F (A F) - dot (prior B N) ((r : ℂ) • m) (A F) := by
    rw [eq_sub_iff_add_eq, ← dot_add_left, sub_add_cancel]
  have e2 : dot (prior B N) ((r : ℂ) • m) (A (F - (r : ℂ) • m)) =
      dot (prior B N) ((r : ℂ) • m) (A F) - (r : ℂ) * (r : ℂ) * dot (prior B N) m (A m) := by
    rw [map_sub, eq_sub_iff_add_eq, map_smul]
    have : dot (prior B N) ((r : ℂ) • m) ((r : ℂ) • A m) =
        (r : ℂ) * (r : ℂ) * dot (prior B N) m (A m) := by
      rw [dot_smul, dot_smul_left, Complex.conj_ofReal, mul_assoc]
    rw [← this, ← dot_add, sub_add_cancel]
  rw [e1, Complex.sub_re] at h1
  rw [e2, Complex.sub_re, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h2
  change (dot (prior B N) m (A m)).re ≤ (r^2)⁻¹ * (dot (prior B N) F (A F)).re
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith only [h1, h2]

omit [Fintype B] in
theorem dense_generators : Dense (Submodule.span ℂ
    (Submonoid.closure (Set.range (p.generator (B := B))) : Set C(B → Spin N, ℂ)) :
      Set C(B → Spin N, ℂ)) := by
  let S := Algebra.adjoin ℂ (Set.range (p.generator (B := B)))
  have hstar : ∀ f ∈ S, star f ∈ S := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem m hm =>
      obtain ⟨⟨x, c⟩, rfl⟩ := hm
      have he : star (p.generator (B := B) (x, c)) = p.generator (x, p.swap c) := by
        ext s
        exact p.coordinate_conj c _
      rw [he]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    | algebraMap r =>
      have he : star (algebraMap ℂ C(B → Spin N, ℂ) r) = algebraMap ℂ C(B → Spin N, ℂ) (conj r) := by
        ext s
        rfl
      rw [he]
      exact S.algebraMap_mem _
    | add a b _ _ ha hb => rw [star_add]; exact S.add_mem ha hb
    | mul a b _ _ ha hb => rw [star_mul']; exact S.mul_mem ha hb
  let A : StarSubalgebra ℂ C(B → Spin N, ℂ) := { S with star_mem' := fun {f} hf => hstar f hf }
  have hsep : A.SeparatesPoints := by
    intro s u hsu
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hsu
    by_contra hn
    push Not at hn
    have hg (c : Fin N) : p.coordinate c (s x).val = p.coordinate c (u x).val :=
      hn _ ⟨p.generator (x, c), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩
    apply hx
    refine Subtype.ext ?_
    ext c
    have h1 := hg c
    have h2 := hg (p.swap c)
    rcases p.values c with e | e | e
    · rw [p.coordinate_zero e, p.coordinate_zero e] at h1
      exact Complex.ofReal_injective h1
    · have e' : p.sign (p.swap c) = -1 := by rw [p.odd, e]
      rw [p.coordinate_one e, p.coordinate_one e] at h1
      have h3 := congrArg Complex.im h1
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, neg_inj] at h3
      exact h3
    · rw [p.coordinate_neg e, p.coordinate_neg e] at h1
      have h3 := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at h3
      exact h3
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [← Algebra.adjoin_eq_span]
  intro f
  have hf : f ∈ A.topologicalClosure := by rw [h]; trivial
  exact hf

/-- All planes together do not exceed a turn with the same pairings of a source. -/
theorem level_le (hβ : 0 ≤ β) (hV : complexPotential V ∈ cone (p.generator (B := B)))
    (hi : Invariant V) (J : Turn N) {b : SpinSpace N} (h1 : ‖p.source‖ = ‖b‖)
    (h2 : ‖p.turn.op p.source‖ = ‖J.op b‖) (t : ℝ) :
    level β (fun _ : B => p.turn) (fun _ => t) V ≤ level β (fun _ : B => J) (fun _ => t) V := by
  let A := motion β p.turn V t
  have hA : Positive (prior B N) A := motion_positive hβ _ V t
  let r := level β (fun _ : B => J) (fun _ => t) V
  have hr : 0 ≤ r := level_nonneg _ _ _ _
  have hg (n : ℕ) : moment (prior B N) A (wavefront B p.source) n ≤
      r^n * moment (prior B N) A (wavefront B b) 0 := by
    have he := congrArg Complex.re (dot_motion_eq hβ hi p.turn J h1 h2 n (t : ℂ))
    change moment (prior B N) A (wavefront B p.source) n =
      moment (prior B N) (motion β J V t) (wavefront B b) n at he
    rw [he]
    exact (motion_positive hβ J V t).moment_le (bounded_top _) _ n
  have hv (f : C(B → Spin N, ℂ)) (hf : f ∈ Submodule.span ℂ
      (Submonoid.closure (Set.range (p.generator (B := B))) : Set C(B → Spin N, ℂ))) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, moment (prior B N) A f n ≤ C * r^n := by
    induction hf using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨C, hC, h⟩ := p.monomial_moment_le hβ hV t hm
      refine ⟨C * moment (prior B N) A (wavefront B b) 0,
        mul_nonneg hC (moment_zero_nonneg _ _), fun n => ?_⟩
      exact (h n).trans ((mul_le_mul_of_nonneg_left (hg n) hC).trans_eq (by ring))
    | zero =>
      refine ⟨0, le_rfl, fun n => ?_⟩
      rw [zero_mul, moment, map_zero]
      simp [dot]
    | add f g _ _ hf hg =>
      obtain ⟨C, hC, h⟩ := hf
      obtain ⟨D, hD, h'⟩ := hg
      refine ⟨2 * (C + D), by positivity, fun n => ?_⟩
      have hn := (hA.pow n).nonneg (f - g)
      have e1 : (dot (prior B N) (f - g) ((A^n) (f - g))).re = 2 * moment (prior B N) A f n +
          2 * moment (prior B N) A g n - moment (prior B N) A (f + g) n := by
        unfold moment
        have hs : f - g = f + (-1 : ℂ) • g := by module
        rw [hs]
        simp only [map_add, map_smul, dot_add, dot_add_left, dot_smul, dot_smul_left, map_neg,
          map_one, Complex.add_re, neg_mul, one_mul, Complex.neg_re]
        ring
      rw [e1] at hn
      have := h n
      have := h' n
      linarith only [hn, h n, h' n]
    | smul c f _ hf =>
      obtain ⟨C, hC, h⟩ := hf
      refine ⟨‖c‖^2 * C, by positivity, fun n => ?_⟩
      have e1 : moment (prior B N) A (c • f) n = ‖c‖^2 * moment (prior B N) A f n := by
        unfold moment
        rw [map_smul, dot_smul, dot_smul_left, ← mul_assoc, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
      rw [e1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h n) (sq_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hrε : 0 < r + ε := add_pos_of_nonneg_of_pos hr hε
  refine top_le ⟨hrε.le, fun f => ?_⟩
  have hc (n : ℕ) : Continuous fun f => moment (prior B N) A f n := by
    have h3 : Continuous fun f : C(B → Spin N, ℂ) => star f * (A^n) f :=
      continuous_star.mul (A^n).continuous
    have h4 : (fun f => moment (prior B N) A f n) = fun f =>
        (dotRight (prior B N) 1 (star f * (A^n) f)).re := by
      funext f
      change (∫ s, conj (f s) * (A^n) f s ∂prior B N).re =
        (∫ s, conj (1:ℂ) * (conj (f s) * (A^n) f s) ∂prior B N).re
      simp only [map_one, one_mul]
    rw [h4]
    exact Complex.continuous_re.comp ((dotRight (prior B N) 1).continuous.comp h3)
  refine p.dense_generators.induction (P := fun f => moment (prior B N) A f 1 ≤
    (r + ε) * moment (prior B N) A f 0) ?_ (isClosed_le (hc 1) ((hc 0).const_mul _)) f
  intro g hg
  obtain ⟨C, hC, h⟩ := hv g hg
  exact hA.moment_one_le_of_growth hrε g fun n => (h n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (le_add_of_nonneg_right hε.le) n) hC)

end Pairing

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
