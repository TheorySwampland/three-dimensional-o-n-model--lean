module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Budget
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vectors whose projections to growing boxes converge exponentially
fast in one moment. This class is closed under sums, limits and shifts,
and a small vector of the class has small increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}

/-- The projection to the letters of a box. -/
abbrev lo (hp : ∀ S x, 0 < entries p S x) (r : ℕ) : Hilbert p →L[ℝ] Hilbert p :=
  (Hilbert.sample p hp).localize (box r)

structure Slim (hp : ∀ S x, 0 < entries p S x) (k : ℕ) (d D : ℝ) (V : Hilbert p) : Prop where
  whole : MemLp V k p.toMeasure ∧ lpNorm V k p.toMeasure ≤ D
  step : ∀ r : ℕ, lpNorm (lo hp (r+1) V - lo hp r V : Hilbert p) k p.toMeasure ≤ D*exp (-(d*r))

variable {hp : ∀ S x, 0 < entries p S x} {k : ℕ} {d d' D D' a : ℝ} {V W : Hilbert p}

theorem step_lp (hk : 1 ≤ k) (hV : MemLp V k p.toMeasure ∧ lpNorm V k p.toMeasure ≤ a) (r n : ℕ) :
    MemLp (lo hp n V - lo hp r V : Hilbert p) k p.toMeasure ∧
      lpNorm (lo hp n V - lo hp r V : Hilbert p) k p.toMeasure ≤ a+a := by
  have h := lp_add hk (lp_localize hp hk (box n) hV) (lp_neg (lp_localize hp hk (box r) hV))
  rwa [← sub_eq_add_neg] at h

omit [Fintype A] [MeasurableSingletonClass A] in
theorem lp_smul (hV : MemLp V k p.toMeasure ∧ lpNorm V k p.toMeasure ≤ a) (c : ℝ) :
    MemLp (c • V : Hilbert p) k p.toMeasure ∧ lpNorm (c • V : Hilbert p) k p.toMeasure ≤ |c| * a := by
  refine ⟨(hV.1.const_smul c).ae_eq (Lp.coeFn_smul c V).symm,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul c V),toReal_eLpNorm,lpNorm_const_smul]
  exact mul_le_mul_of_nonneg_left hV.2 (abs_nonneg c)

theorem Slim.nonneg (h : Slim hp k d D V) : 0 ≤ D := lpNorm_nonneg.trans h.whole.2

theorem Slim.mono (h : Slim hp k d D V) (hd : d' ≤ d) (hD : D ≤ D') : Slim hp k d' D' V :=
  ⟨⟨h.whole.1,h.whole.2.trans hD⟩,fun r => (h.step r).trans (mul_le_mul hD
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg r)))) (Real.exp_pos _).le
      (h.nonneg.trans hD))⟩

theorem Slim.add (hk : 1 ≤ k) (hV : Slim hp k d D V) (hW : Slim hp k d D' W) : Slim hp k d (D+D') (V+W) := by
  refine ⟨lp_add hk hV.whole hW.whole,fun r => ?_⟩
  have h := (lp_add hk ⟨(step_lp hk hV.whole r (r+1)).1,hV.step r⟩ ⟨(step_lp hk hW.whole r (r+1)).1,hW.step r⟩).2
  rw [map_add,map_add,add_sub_add_comm,add_mul]
  exact h

theorem Slim.smul (hk : 1 ≤ k) (hV : Slim hp k d D V) (c : ℝ) : Slim hp k d (|c| * D) (c • V) := by
  refine ⟨lp_smul hV.whole c,fun r => ?_⟩
  rw [map_smul,map_smul,← smul_sub,mul_assoc]
  exact (lp_smul ⟨(step_lp hk hV.whole r (r+1)).1,hV.step r⟩ c).2

theorem Slim.neg (hk : 1 ≤ k) (hV : Slim hp k d D V) : Slim hp k d D (-V) := by
  have h := hV.smul hk (-1)
  rwa [neg_one_smul,abs_neg,abs_one,one_mul] at h

theorem Slim.zero : Slim hp k d 0 (0 : Hilbert p) := by
  have hz : lpNorm (0 : Hilbert p) k p.toMeasure = 0 := by
    rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),eLpNorm_zero,ENNReal.toReal_zero]
  refine ⟨⟨MemLp.zero.ae_eq (Lp.coeFn_zero ..).symm,hz.le⟩,fun r => ?_⟩
  rw [map_zero,map_zero,sub_zero,hz,zero_mul]

theorem Slim.sum {I : Type*} (hk : 1 ≤ k) (s : Finset I) {X : I → Hilbert p} {E : I → ℝ}
    (h : ∀ i ∈ s, Slim hp k d (E i) (X i)) : Slim hp k d (∑ i ∈ s, E i) (∑ i ∈ s, X i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Slim.zero
  | cons i s hi ih =>
    rw [sum_cons,sum_cons]
    exact (h i (mem_cons_self i s)).add hk (ih fun j hj => h j (mem_cons_of_mem hj))

theorem Slim.limit (hk : 1 ≤ k) {X : ℕ → Hilbert p} (ht : Tendsto X atTop (𝓝 V))
    (h : ∀ᶠ n in atTop, Slim hp k d D (X n)) : Slim hp k d D V := by
  obtain ⟨n₀,h₀⟩ := h.exists
  refine ⟨limit_moment h₀.nonneg ht (h.mono fun n hn => hn.whole),fun r => ?_⟩
  have h₁ : Tendsto (fun n => lo hp (r+1) (X n) - lo hp r (X n)) atTop (𝓝 (lo hp (r+1) V - lo hp r V)) :=
    (((lo hp (r+1)).continuous.tendsto V).comp ht).sub (((lo hp r).continuous.tendsto V).comp ht)
  exact (limit_moment (mul_nonneg h₀.nonneg (Real.exp_pos _).le) h₁
    (h.mono fun n hn => ⟨(step_lp hk hn.whole r (r+1)).1,hn.step r⟩)).2

/-- A sum over all sites. -/
theorem Slim.series (hk : 1 ≤ k) {X : Site → Hilbert p} {E : Site → ℝ} (hX : HasSum X V) (hE : Summable E)
    (h : ∀ v, Slim hp k d (E v) (X v)) : Slim hp k d (∑' v, E v) V := by
  have hb : Tendsto (fun N : ℕ => box N) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ => Critical.Cut.box_subset) fun x => by
      obtain ⟨n,hn⟩ := (StatisticalMechanics.eventually_subset_box {x}).exists
      exact ⟨n,hn (mem_singleton_self x)⟩
  refine Slim.limit hk (hX.comp hb) (.of_forall fun N => ?_)
  exact (Slim.sum hk (box N) fun v _ => h v).mono le_rfl
    (hE.sum_le_tsum _ fun v _ => (h v).nonneg)

/-- A small vector of the class has small increments. -/
theorem Slim.shrink (hk : 1 ≤ k) (h : Slim hp k d D V) (ha : lpNorm V k p.toMeasure ≤ a) (haD : a ≤ D) :
    Slim hp k (d/2) (2*√(a*D)) V := by
  have ha₀ : 0 ≤ a := lpNorm_nonneg.trans ha
  have h₁ : a ≤ √(a*D) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine ⟨⟨h.whole.1,ha.trans (by linarith only [h₁,ha₀])⟩,fun r => ?_⟩
  have h₂ := h.step r
  have h₃ := (step_lp hk (hp := hp) ⟨h.whole.1,ha⟩ r (r+1)).2
  have h₀ : 0 ≤ lpNorm (lo hp (r+1) V - lo hp r V : Hilbert p) k p.toMeasure := lpNorm_nonneg
  have he : exp (-(d*r)) = exp (-(d/2*r))^2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg ha₀ h.nonneg),← he]
  calc
    _ = lpNorm (lo hp (r+1) V - lo hp r V : Hilbert p) k p.toMeasure*
        lpNorm (lo hp (r+1) V - lo hp r V : Hilbert p) k p.toMeasure := sq _
    _ ≤ (a+a)*(D*exp (-(d*r))) := mul_le_mul h₃ h₂ h₀ (by positivity)
    _ ≤ _ := by
      have := mul_nonneg (mul_nonneg ha₀ h.nonneg) (Real.exp_pos (-(d*r))).le
      linarith only [this]

theorem Slim.decays (hk : 1 ≤ k) (hd : 0 < d) (h : Slim hp k d D V) :
    Decays p k (d/2) (D*exp d*(1-exp (-(d/2)))⁻¹) (canon hp V) := by
  refine canon_decays hp V hd ?_ fun r => (h.step r).trans_eq ?_
  · refine (lp_localize hp hk (box 0) h.whole).2.trans (le_mul_of_one_le_right h.nonneg (Real.one_le_exp hd.le))
  · rw [mul_assoc,← Real.exp_add]
    congr 2
    push_cast
    ring

theorem Slim.tendsto (hk : 2 ≤ k) (hd : 0 < d) (h : Slim hp k d D V) :
    Tendsto (fun n => lo hp n V) atTop (𝓝 V) := by
  have hs := (canon_hasSum hp V (half_pos hd) hk (h.decays (by omega) hd)).tendsto_sum_nat
  exact (hs.comp (tendsto_add_atTop_nat 1)).congr fun n => canon_sum hp V n

/-- The distance from the projection to a box. -/
theorem Slim.tail (hk : 2 ≤ k) (hd : 0 < d) (h : Slim hp k d D V) (m : ℕ) :
    MemLp (V - lo hp m V : Hilbert p) k p.toMeasure ∧
      lpNorm (V - lo hp m V : Hilbert p) k p.toMeasure ≤ D*(1-exp (-d))⁻¹*exp (-(d*m)) := by
  have hk' : 1 ≤ k := by omega
  have hq : exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hd])
  have hq' : 0 < 1-exp (-d) := sub_pos.mpr hq
  have hs (N : ℕ) : lpNorm (lo hp (m+N) V - lo hp m V : Hilbert p) k p.toMeasure ≤
      ∑ i ∈ range N, D*exp (-(d*m))*exp (-d)^i := by
    induction N with
    | zero =>
      rw [add_zero,sub_self,range_zero,sum_empty,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),
        eLpNorm_zero,ENNReal.toReal_zero]
    | succ N ih =>
      have h₁ := lp_add hk' ⟨(step_lp (hp := hp) hk' h.whole m (m+N)).1,ih⟩
        ⟨(step_lp hk' h.whole (m+N) (m+N+1)).1,h.step (m+N)⟩
      rw [sub_add_sub_cancel'] at h₁
      rw [sum_range_succ]
      refine h₁.2.trans_eq (congrArg (_ + ·) ?_)
      rw [mul_assoc,← Real.exp_natCast_mul,← Real.exp_add]
      congr 2
      push_cast
      ring
  refine limit_moment (X := fun N => lo hp (m+N) V - lo hp m V)
    (mul_nonneg (mul_nonneg h.nonneg (inv_nonneg.mpr hq'.le)) (Real.exp_pos _).le)
    (((h.tendsto hk hd).comp (tendsto_add_atTop_nat m) |>.congr fun N => by
      change lo hp (N+m) V = _; rw [add_comm]).sub_const _)
    (.of_forall fun N => ⟨(step_lp hk' h.whole m (m+N)).1,(hs N).trans ?_⟩)
  rw [← mul_sum]
  calc
    _ ≤ D*exp (-(d*m))*(1-exp (-d))⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h.nonneg (Real.exp_pos _).le)
      rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hq]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hq).sum_le_tsum _ fun i _ => by positivity
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
