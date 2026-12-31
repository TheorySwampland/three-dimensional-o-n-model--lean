module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The outer radius may grow along the visit. The uniform tail
and compact convergence determine the same reference value for
every such rate admitted by the scalar price interval. -/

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

theorem matched {Q : ℕ → ℝ} {p : ℝ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ i in u, dist (Q i) (p R) < ε) :
    Tendsto Q u (𝓝 (limUnder atTop p)) ∧ Tendsto p atTop (𝓝 (limUnder atTop p)) := by
  have hc : Cauchy (Filter.map Q (u : Filter ℕ)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨R, hR⟩ := (h _ (half_pos he)).exists
    refine ⟨Metric.ball (p R) (ε/2), hR, ?_⟩
    intro x hx y hy
    exact ((dist_triangle _ (p R) _).trans_lt (add_lt_add (Metric.mem_ball.mp hx)
      ((dist_comm ..).trans_lt (Metric.mem_ball.mp hy)))).trans_eq (add_halves ε)
  obtain ⟨c, hc⟩ := cauchy_iff_exists_le_nhds.mp hc
  have hq : Tendsto Q u (𝓝 c) := hc
  have hp : Tendsto p atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [h _ (half_pos he)] with R hR
    obtain ⟨i, hi, hi'⟩ := (hR.and (Metric.tendsto_nhds.mp hq _ (half_pos he))).exists
    exact ((dist_triangle _ (Q i) _).trans_lt (add_lt_add ((dist_comm ..).trans_lt hi)
      hi')).trans_eq (add_halves ε)
  rw [hp.limUnder_eq]
  exact ⟨hq, hp⟩

def value {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (h s : ℝ) := limUnder atTop (fun R => average A R h s)

open Equator.Quiet.Profile (Primitive)

variable {c P : ℝ} {M r L : ℕ → ℝ}

include hF ht hν hu

theorem limit (hh : 0 < h) (hr : 4*h < exp (s-1)) (hP : 0 ≤ P)
    (hL : Tendsto L u atTop)
    (he : ∀ᶠ i in u, L i ≤ exp (c * M i) ∧ 0 < a i ∧ r i ∈ Icc (0:ℝ) (1/2) ∧
      Primitive (F i).ν (F i).V (exp (F i).t) (M i) c P (r i) (a i) (F i).A) :
    Tendsto (fun i => (F i).traceAverage (L i) h s / a i) u (𝓝 (value A h s)) ∧
      Tendsto (fun R => average A R h s) atTop (𝓝 (value A h s)) := by
  obtain ⟨R₀, T, C, hR₀, _, hc⟩ := average_tail hν s
  refine matched fun ε hε => ?_
  have hv := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul (C*P)
  rw [mul_zero] at hv
  filter_upwards [eventually_ge_atTop R₀, hv.eventually_lt_const (half_pos hε)] with R hR hb
  have hl := average_limit A hF ht hν hu hh hr (hR₀.trans_le hR)
  filter_upwards [he, hL.eventually_ge_atTop R, ht.eventually_ge_atTop T,
    Metric.tendsto_nhds.mp hl _ (half_pos hε)] with i hi hi' ht' hq
  have hd : dist ((F i).traceAverage (L i) h s / a i)
      ((F i).traceAverage R h s / a i) < ε/2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hi.2.1]
    refine lt_of_le_of_lt ?_ hb
    exact (div_le_div_of_nonneg_right (hc (u := h) (hF i) ht' hR hi' hi.1 hP hi.2.1
      hi.2.2.1 hi.2.2.2) hi.2.1.le).trans_eq (by have := hi.2.1; field_simp)
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add hd hq)).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
