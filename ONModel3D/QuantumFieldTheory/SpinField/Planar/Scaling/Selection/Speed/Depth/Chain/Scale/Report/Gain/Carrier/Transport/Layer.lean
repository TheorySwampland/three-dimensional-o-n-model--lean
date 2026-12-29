module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Canonical layers of a sum of vectors with exponential tails. The
vector with index `l` starts on a box of size `2*(l/W)+4`, so one block
of width `W` multiplies the available decay rate by a half of `W`. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Restart
open Carrier.Feedback (summed)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A}

private noncomputable def stage (hp : ∀ S x, 0 < entries p S x) (W : ℕ) (X : ℕ → Hilbert p)
    (l n : ℕ) : Hilbert p :=
  if 2*(l/W)+4 ≤ n then (Hilbert.sample p hp).localize (box n) (X l) else 0

private theorem stage_memLp (hp : ∀ S x, 0 < entries p S x) (W : ℕ) (X : ℕ → Hilbert p)
    {k : ℕ} (hk : 1 ≤ k) (hX : ∀ l, MemLp (X l) k p.toMeasure) (l n : ℕ) :
    MemLp (stage hp W X l n) k p.toMeasure := by
  unfold stage
  split_ifs with h
  · exact (localize_moment hp (box n) (X l) k hk).trans_lt (hX l)
  · exact (MemLp.zero (ε := ℝ)).ae_eq (Lp.coeFn_zero ℝ 2 p.toMeasure).symm

private theorem stage_fixed (hp : ∀ S x, 0 < entries p S x) (W : ℕ) (X : ℕ → Hilbert p)
    (l : ℕ) {m n : ℕ} (h : m ≤ n) :
    (Hilbert.sample p hp).localize (box n) (stage hp W X l m) = stage hp W X l m := by
  unfold stage
  split_ifs
  · exact (Hilbert.sample p hp).localize_large (Critical.Cut.box_subset h) _
  · exact map_zero _

private theorem slice (hp : ∀ S x, 0 < entries p S x) (X : Hilbert p) {k : ℕ} (hk : 1 ≤ k)
    (hX : MemLp X k p.toMeasure) {c C E : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hE : 0 ≤ E) {n : ℕ}
    (hn : 1 ≤ n)
    (h₁ : lpNorm (X-(Hilbert.sample p hp).localize (box (n-1)) X : Hilbert p) k p.toMeasure ≤
      C*exp (-(c*(n-1:ℕ)))*E)
    (h₂ : lpNorm (X-(Hilbert.sample p hp).localize (box n) X : Hilbert p) k p.toMeasure ≤
      C*exp (-(c*n))*E) :
    lpNorm ((Hilbert.sample p hp).localize (box n) X-
      (Hilbert.sample p hp).localize (box (n-1)) X : Hilbert p) k p.toMeasure ≤
      2*C*exp c*exp (-(c*n))*E := by
  have hr (S : Finset Site) :
      MemLp (X-(Hilbert.sample p hp).localize S X : Hilbert p) k p.toMeasure :=
    (residual_moment hp X hk hX S).1
  have he : (Hilbert.sample p hp).localize (box n) X-(Hilbert.sample p hp).localize (box (n-1)) X =
      (X-(Hilbert.sample p hp).localize (box (n-1)) X)-
        (X-(Hilbert.sample p hp).localize (box n) X) := by abel
  rw [he,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_sub _ _),toReal_eLpNorm]
  refine (lpNorm_sub_le (hr _) (by exact_mod_cast hk)).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ : exp (-(c*(n-1:ℕ))) = exp c*exp (-(c*n)) := by
    rw [Nat.cast_sub hn,Nat.cast_one,← Real.exp_add]
    congr 1
    ring
  have h₄ : exp (-(c*n)) ≤ exp c*exp (-(c*n)) :=
    le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hc.le)
  rw [h₃]
  calc
    _ ≤ C*(exp c*exp (-(c*n)))*E+C*(exp c*exp (-(c*n)))*E := by gcongr
    _ = _ := by ring

private theorem step (hp : ∀ S x, 0 < entries p S x) (W : ℕ) (X : ℕ → Hilbert p) {k : ℕ}
    (hk : 1 ≤ k) (hX : ∀ l, MemLp (X l) k p.toMeasure) {c C E : ℝ} (hC : 0 ≤ C) (l n : ℕ)
    (hE : lpNorm (X l) k p.toMeasure ≤ E)
    (ht : ∀ s, 2*(l/W)+4 ≤ s → lpNorm (X l-(Hilbert.sample p hp).localize (box s) (X l) :
      Hilbert p) k p.toMeasure ≤ C*exp (-(c*s))*E) (hc : 0 < c) :
    lpNorm (stage hp W X l n-stage hp W X l (n-1) : Hilbert p) k p.toMeasure ≤
      (if n = 2*(l/W)+4 then E else 0)+2*C*exp c*exp (-(c*n))*E := by
  have hE' : 0 ≤ E := lpNorm_nonneg.trans hE
  have hrest : 0 ≤ 2*C*exp c*exp (-(c*n))*E := by positivity
  rcases lt_trichotomy n (2*(l/W)+4) with h | h | h
  · rw [stage,stage,ite_eq_right (by omega),ite_eq_right (by omega),sub_self,ite_eq_right h.ne,
      zero_add,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 p.toMeasure),eLpNorm_zero]
    exact hrest
  · rw [stage,stage,ite_eq_left h.ge,ite_eq_right (by omega),sub_zero,ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_right hrest)
    refine le_trans ?_ hE
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hX l).ne (localize_moment hp (box n) (X l) k hk)
  · rw [stage,stage,ite_eq_left h.le,ite_eq_left (by omega),ite_eq_right h.ne',zero_add]
    exact slice hp (X l) hk (hX l) hC hc hE' (by omega) (ht (n-1) (by omega)) (ht n h.le)

private theorem weigh {W : ℕ} {c C d E : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < d) (hE : 0 ≤ E) (l N : ℕ) :
    ∑ n ∈ range N, exp (min (c/2) (d*W/2)*n)*
      ((if n = 2*(l/W)+4 then E else 0)+2*C*exp c*exp (-(c*n))*E) ≤
      (exp (2*c)+2*C*exp c/(1-exp (-(c/2))))*(exp (d*l)*E) := by
  let δ := min (c/2) (d*W/2)
  have hδ : δ ≤ c/2 := min_le_left _ _
  have hδ' : δ ≤ d*W/2 := min_le_right _ _
  let S := 2*(l/W)+4
  have hr : exp (-(c/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc])
  have h₁ : exp (δ*S) ≤ exp (2*c)*exp (d*l) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl : ((l/W:ℕ):ℝ)*W ≤ l := by exact_mod_cast Nat.div_mul_le_self l W
    have hs : (S:ℝ) = 2*((l/W:ℕ):ℝ)+4 := by unfold S; push_cast; rfl
    rw [hs]
    nlinarith only [mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg (α := ℝ) (l/W)),hδ,
      mul_le_mul_of_nonneg_left hl hd.le]
  have h₂ : ∑ n ∈ range N, exp (δ*n)*(if n = S then E else 0) ≤ exp (δ*S)*E := by
    simp only [mul_ite,mul_zero,sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have h₃ : ∑ n ∈ range N, exp (δ*n)*(2*C*exp c*exp (-(c*n))*E) ≤
      2*C*exp c*E*(1-exp (-(c/2)))⁻¹ := by
    rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one
      (Real.exp_pos _).le hr).sum_le_tsum (range N) fun _ _ => by positivity) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    have hh : exp (δ*n)*exp (-(c*n)) ≤ exp (-(c/2))^n := by
      rw [← Real.exp_natCast_mul,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) n)]
    calc
      _ = 2*C*exp c*E*(exp (δ*n)*exp (-(c*n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  have hone : E ≤ exp (d*l)*E := le_mul_of_one_le_left hE (Real.one_le_exp (by positivity))
  have hr' : 0 < 1-exp (-(c/2)) := sub_pos.mpr hr
  simp only [mul_add,sum_add_distrib]
  calc
    _ ≤ exp (2*c)*exp (d*l)*E+2*C*exp c*(exp (d*l)*E)*(1-exp (-(c/2)))⁻¹ := by
      refine add_le_add (h₂.trans (mul_le_mul_of_nonneg_right h₁ hE)) (h₃.trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hone (by positivity))
        (inv_nonneg.mpr hr'.le)
    _ = _ := by ring

/-- A sum of vectors with exponential tails is again a sum of words with
an exponential budget. -/
theorem relayer (hp : ∀ S x, 0 < entries p S x) {k : ℕ} (hk : 2 ≤ k) {c C d D : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d) {W : ℕ} (hW : 0 < W) (X : ℕ → Hilbert p)
    (E : ℕ → ℝ) (hX : ∀ l, MemLp (X l) k p.toMeasure)
    (hE : ∀ l, lpNorm (X l) k p.toMeasure ≤ E l)
    (ht : ∀ l s, 2*(l/W)+4 ≤ s → lpNorm (X l-(Hilbert.sample p hp).localize (box s) (X l) :
      Hilbert p) k p.toMeasure ≤ C*exp (-(c*s))*E l)
    (hs : Summable fun l : ℕ => exp (d*l)*E l) (hD : ∑' l : ℕ, exp (d*l)*E l ≤ D) :
    ∃ g : ∀ r, Word A r → ℝ, Decays p k (min (c/2) (d*W/2))
      ((exp (2*c)+2*C*exp c/(1-exp (-(c/2))))*D) g ∧ summed p g = ∑' l, X l := by
  let P := Hilbert.sample p hp
  let Y := stage hp W X
  let T (n : ℕ) := ∑' l, Y l n
  let δ := min (c/2) (d*W/2)
  let G := exp (2*c)+2*C*exp c/(1-exp (-(c/2)))
  have hk₁ : 1 ≤ k := by omega
  have hE' (l : ℕ) : 0 ≤ E l := lpNorm_nonneg.trans (hE l)
  have hG : 0 ≤ G := by
    have : 0 < 1-exp (-(c/2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hc]))
    unfold G
    positivity
  have hzero {l n : ℕ} (h : W*(n+1) ≤ l) : Y l n = 0 := by
    have hl : n+1 ≤ l/W := (Nat.le_div_iff_mul_le hW).mpr ((Nat.mul_comm _ _).trans_le h)
    exact ite_eq_right (by omega)
  have hT {n L : ℕ} (h : W*(n+1) ≤ L) : T n = ∑ l ∈ range L, Y l n :=
    tsum_eq_sum fun l hl => hzero (h.trans (not_lt.mp fun h' => hl (mem_range.mpr h')))
  have hfix {m n : ℕ} (h : m ≤ n) : P.localize (box n) (T m) = T m := by
    rw [hT le_rfl,map_sum]
    exact sum_congr rfl fun l _ => stage_fixed hp W X l h
  let g (n : ℕ) (x : Word A n) : ℝ := P.average (box n) x (T n-T (n-1))
  have hg (n : ℕ) : (Hilbert.tests p).expand (box n) (g n) = T n-T (n-1) := by
    refine (P.localize_apply (box n) (T n-T (n-1))).symm.trans ?_
    rw [map_sub,hfix le_rfl,hfix (Nat.sub_le n 1)]
  have hsize {n L : ℕ} (h : W*(n+1) ≤ L) : layer_size p k g n ≤ ∑ l ∈ range L,
      ((if n = 2*(l/W)+4 then E l else 0)+2*C*exp c*exp (-(c*n))*E l) := by
    have he : T n-T (n-1) = ∑ l ∈ range L, (Y l n-Y l (n-1)) := by
      rw [sum_sub_distrib,← hT h,← hT ((Nat.mul_le_mul_left W (by omega)).trans h)]
    rw [layer_size,hg,he]
    refine (Layer.finite_lp (range L) _ hk₁ fun l _ => ?_).trans (sum_le_sum fun l _ =>
      step hp W X hk₁ hX hC l n (hE l) (ht l) hc)
    exact ((stage_memLp hp W X hk₁ hX l n).sub (stage_memLp hp W X hk₁ hX l (n-1))).ae_eq
      (Lp.coeFn_sub _ _).symm
  have hpartial (N : ℕ) : ∑ n ∈ range N, exp (δ*n)*layer_size p k g n ≤ G*D := by
    calc
      _ ≤ ∑ n ∈ range N, exp (δ*n)*∑ l ∈ range (W*N),
          ((if n = 2*(l/W)+4 then E l else 0)+2*C*exp c*exp (-(c*n))*E l) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
          (hsize (Nat.mul_le_mul_left W (mem_range.mp hn))) (Real.exp_pos _).le
      _ = ∑ l ∈ range (W*N), ∑ n ∈ range N, exp (δ*n)*
          ((if n = 2*(l/W)+4 then E l else 0)+2*C*exp c*exp (-(c*n))*E l) := by
        simp only [mul_sum]
        exact sum_comm
      _ ≤ ∑ l ∈ range (W*N), G*(exp (d*l)*E l) :=
        sum_le_sum fun l _ => weigh hc hC hd (hE' l) l N
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ fun l _ =>
          mul_nonneg (Real.exp_pos _).le (hE' l)).trans hD) hG
  have hpos (n : ℕ) : 0 ≤ exp (δ*n)*layer_size p k g n :=
    mul_nonneg (Real.exp_pos _).le lpNorm_nonneg
  have hdec : Decays p k δ (G*D) g :=
    ⟨summable_of_sum_range_le hpos hpartial,Real.tsum_le_of_sum_range_le hpos hpartial⟩
  refine ⟨g,hdec,?_⟩
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hlim : Tendsto T atTop (𝓝 (∑' l, X l)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := E) ?_ (fun l => ?_)
      (.of_forall fun n l => ?_)
    · refine hs.of_nonneg_of_le hE' fun l => le_mul_of_one_le_left (hE' l) ?_
      exact Real.one_le_exp (by positivity)
    · refine (full_localize hp (X l)).congr' ?_
      filter_upwards [eventually_ge_atTop (2*(l/W)+4)] with n hn
      exact (ite_eq_left hn).symm
    · refine (Meet.Reading.Orbit.Moment.two_le hk (stage_memLp hp W X hk₁ hX l n)).trans ?_
      refine le_trans ?_ (hE l)
      unfold stage
      split_ifs
      · rw [← toReal_eLpNorm,← toReal_eLpNorm]
        exact ENNReal.toReal_mono (hX l).ne (localize_moment hp (box n) (X l) k hk₁)
      · rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 p.toMeasure),eLpNorm_zero]
        exact lpNorm_nonneg
  have hsum : Summable fun n => (Hilbert.tests p).expand (box n) (g n) := by
    refine Summable.of_norm_bounded hdec.summable fun n => ?_
    refine (Meet.Reading.Orbit.Moment.two_le hk (expand_memLp p (box n) (g n) k)).trans ?_
    exact le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_exp (by positivity))
  have hpart (N : ℕ) : ∑ n ∈ range (N+1), (Hilbert.tests p).expand (box n) (g n) = T N := by
    induction N with
    | zero =>
      have h₀ : T 0 = 0 := by
        rw [hT le_rfl]
        exact sum_eq_zero fun l _ => ite_eq_right (by omega)
      rw [sum_range_one,hg,h₀,sub_zero]
    | succ N ih => rw [sum_range_succ,ih,hg,Nat.add_sub_cancel,add_sub_cancel]
  exact tendsto_nhds_unique ((hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
    hpart) hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport
