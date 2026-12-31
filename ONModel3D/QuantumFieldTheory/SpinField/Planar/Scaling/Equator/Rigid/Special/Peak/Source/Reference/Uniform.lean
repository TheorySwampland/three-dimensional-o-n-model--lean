module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same cutoff removal controls the reference trace before
integration in logarithmic separation. This gives a uniform
bound for the signed windows used to differentiate the unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Mixed (Symbol Table)
open Cloud (time to_integer)
open Stress.Fixed.Construction.Response (mesh)
open Peak.Wall (terminal)
open Equator.Quiet.Profile (amp amp_pos level width bump)
open Frame (traceWord)
open Selection.Observation.Estimate.Single (spin)

variable {F : ℕ → Frame} {a : ℕ → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {u : Ultrafilter ℕ} {v : ℕ → ℝ} {s b h R : ℝ}

open Source.Lattice (siteAt Varying)
open Equator.Quiet.Profile.Insertion (cut_smooth cut_one cut_zero)
open Equator.Quiet.Profile (bump_smooth bump_support)
variable (A : Table u ν (time F) (reading F a))
    (hF : ∀ i, (F i).ν = ν) (ht : Tendsto (time F) u atTop)
    (hν : IsFreeBoundaryState betaChi ν)
    (hu : (u : Filter ℕ) ≤ atTop)

open Equator.Quiet.Profile (Primitive)

def traceAt (F : Frame) (L h s : ℝ) := F.traceSum L h (F.tracePoint s 0)

def pointValue {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (h s : ℝ) :=
  limUnder atTop (fun R => localValue A R h s 0)

theorem traceAt_eq (F : Frame) (L h s v : ℝ) :
    traceAt F L h (s-v) = F.traceSum L h (F.tracePoint s v) := by
  rw [traceAt, Frame.tracePoint, Frame.tracePoint, sub_zero, ← add_sub_assoc]

variable {c P : ℝ} {M r L : ℕ → ℝ}

include hF ht hν hu

theorem trace_limit (hh : 0 < h) (hr : 4*h < exp (s-1)) (hP : 0 ≤ P)
    (hL : Tendsto L u atTop)
    (he : ∀ᶠ i in u, L i ≤ exp (c * M i) ∧ 0 < a i ∧ r i ∈ Icc (0:ℝ) (1/2) ∧
      Primitive (F i).ν (F i).V (exp (F i).t) (M i) c P (r i) (a i) (F i).A)
    {w : ℕ → ℝ} (hw : Tendsto w u (𝓝 s)) :
    Tendsto (fun i => traceAt (F i) (L i) h (w i) / a i) u (𝓝 (pointValue A h s)) := by
  obtain ⟨k, N, q, C, hk, hN, hq, hC, hc⟩ := remote hν
  let v i := s - w i
  have hv : Tendsto v u (𝓝 0) := by simpa only [sub_self] using hw.const_sub s
  have hb : ∀ᶠ i in u, |v i| ≤ 1 := hv.abs.eventually_le_const (by norm_num)
  have eq (i : ℕ) (L' : ℝ) : traceAt (F i) L' h (w i) =
      (F i).traceSum L' h ((F i).tracePoint s (v i)) := by
    rw [← traceAt_eq, show s - v i = w i by unfold v; ring]
  refine (matched (p := fun R => localValue A R h s 0) ?_).1
  intro ε hε
  have hg := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul (allowance C s*P)
  rw [mul_zero] at hg
  filter_upwards [eventually_ge_atTop (minimum k s), hg.eventually_lt_const (half_pos hε)]
    with R hR hg'
  have hl := sum_limit A hF ht hν hu hh hr ((minimum_pos k s).trans_le hR)
    (by norm_num : |(0:ℝ)| ≤ 1) hv
  filter_upwards [he, hb, hL.eventually_ge_atTop R, ht.eventually_ge_atTop (threshold N s),
    Metric.tendsto_nhds.mp hl _ (half_pos hε)] with i hi hvi hi' ht' hq'
  rw [eq]
  have hd : dist ((F i).traceSum (L i) h ((F i).tracePoint s (v i)) / a i)
      ((F i).traceSum R h ((F i).tracePoint s (v i)) / a i) < ε/2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hi.2.1]
    refine lt_of_le_of_lt ?_ hg'
    have hj := sum_tail (F := F i) hC hk hN hq (by rwa [hF]) ht' hR hi' hi.1
      hi.2.2.1 hP hi.2.1 hi.2.2.2 hvi h
    exact (div_le_div_of_nonneg_right hj hi.2.1.le).trans_eq (by have := hi.2.1; field_simp)
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add hd hq')).trans_eq (add_halves ε)

include A in
theorem trace_bound {B : ℝ} (hh : 0 < h) (hr : 4*h < exp (-B-1)) (hP : 0 ≤ P)
    (hL : Tendsto L u atTop)
    (he : ∀ᶠ i in u, L i ≤ exp (c * M i) ∧ 0 < a i ∧ r i ∈ Icc (0:ℝ) (1/2) ∧
      Primitive (F i).ν (F i).V (exp (F i).t) (M i) c P (r i) (a i) (F i).A) :
    ∃ D > (0:ℝ), ∀ᶠ i in u, ∀ s, |s| ≤ B → |traceAt (F i) (L i) h s| ≤ D * a i := by
  have hx : Varying u (Icc (-B) B) (fun i s => traceAt (F i) (L i) h s / a i)
      (pointValue A h) := fun s hs _ hw =>
    trace_limit A hF ht hν hu hh (hr.trans_le (exp_le_exp.mpr (sub_le_sub hs.1 le_rfl)))
      hP hL he (hw.mono_right nhdsWithin_le_nhds)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.continuous hu)
  refine ⟨|D|+1, by positivity, ?_⟩
  filter_upwards [he, Metric.tendstoUniformlyOn_iff.mp (hx.uniform hu isCompact_Icc) _ one_pos]
    with i hi hj s hs
  have hd := (dist_comm ..).trans_le (hj s (abs_le.mp hs)).le
  have hu' := (norm_le_norm_add_const_of_dist_le hd).trans
    (add_le_add ((hD s (abs_le.mp hs)).trans (le_abs_self D)) le_rfl)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hi.2.1, div_le_iff₀ hi.2.1] at hu'
  exact hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
