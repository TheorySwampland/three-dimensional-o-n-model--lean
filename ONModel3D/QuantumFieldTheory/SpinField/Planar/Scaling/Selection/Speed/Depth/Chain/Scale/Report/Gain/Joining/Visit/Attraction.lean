module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Contraction
import Mathlib.Tactic.Linarith

/-! An attracting block controls every intermediate report depth.
The finite prefix is allowed to depend on the base reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Filter _root_.Metric
open scoped Topology NNReal

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : X → E → E}
    {o : X} {s : Set E} {L : E →L[ℝ] ℝ} {ε : ℝ} {y : E}

omit [NormedSpace ℝ E] in
private theorem tendsto_of_blocks {f : E → E} {z : E} {N : ℕ} (hN : 0 < N)
    (hf : f y = y) (hc : ContinuousAt f y)
    (ht : Tendsto (fun n => (f^[N])^[n] z) atTop (𝓝 y)) :
    Tendsto (fun n => f^[n] z) atTop (𝓝 y) := by
  intro S hS
  have hr : ∀ᶠ k in atTop, ∀ j ∈ Finset.range N, f^[j] ((f^[N])^[k] z) ∈ S := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    have hj := (hc.iterate hf j).tendsto
    rw [show f^[j] y = y from Function.IsFixedPt.iterate hf j] at hj
    exact (hj.comp ht) hS
  obtain ⟨m,hm⟩ := eventually_atTop.mp hr
  apply eventually_atTop.mpr
  refine ⟨m * N,fun n hn => ?_⟩
  have he := hm (n/N) ((Nat.le_div_iff_mul_le hN).mpr hn) (n%N)
    (Finset.mem_range.mpr (Nat.mod_lt n hN))
  rw [← Function.iterate_mul,← Function.iterate_add_apply,Nat.mod_add_div] at he
  exact he

omit [NormedSpace ℝ E] in
private theorem block_attracts {f : E → E} {z : E} {r : ℝ} (hz : ‖z-y‖ < r)
    (h : ∀ x, ‖x-y‖ < r → ‖f x - y‖ ≤ 1/2 * ‖x-y‖) :
    Tendsto (fun n => f^[n] z) atTop (𝓝 y) := by
  have hu (n : ℕ) : ‖f^[n] z - y‖ ≤ (1/2)^n * ‖z-y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := pow_le_one₀ (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num) (n := n)
      have hv := ih.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hh).trans_lt hz)
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (h _ hv).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
    (by norm_num)).mul_const ‖z-y‖
  rw [zero_mul] at ht
  refine _root_.Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  exact (dist_eq_norm_sub _ _).trans_lt ((hu n).trans_lt hn)

theorem Contract.nearby_orbit [CompleteSpace E] {U W : X → E}
    (h : Contract (G o) s L ε) (hy : U o ∈ s)
    (hg : ∀ z, AnalyticAt ℝ (fun p : X × E => G p.1 p.2) (o,z))
    (hU : ContinuousAt U o) (hW : ContinuousAt W o)
    (hf : ∀ᶠ x in 𝓝 o, G x (U x) = U x)
    (ht : Tendsto (fun n => (G o)^[n] (W o)) atTop (𝓝 (U o))) :
    ∀ᶠ x in 𝓝 o, Tendsto (fun n => (G x)^[n] (W x)) atTop (𝓝 (U x)) := by
  obtain ⟨N,hN,S,hS,hb⟩ := h.block hy hf.self_of_nhds (hg _)
  obtain ⟨r,hr,hs⟩ := _root_.Metric.mem_nhds_iff.mp hS
  obtain ⟨m,hm⟩ := (ht.eventually (ball_mem_nhds _ (half_pos hr))).exists
  have hc (n : ℕ) : ContinuousAt (fun x => (G x)^[n] (W x)) o := by
    induction n with
    | zero => exact hW
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact (hg ((G o)^[n] (W o))).continuousAt.comp_of_eq (continuousAt_id.prodMk ih) rfl
  have hm' : dist ((G o)^[m] (W o)) (U o) < r/2 := hm
  have hv : Tendsto (fun x => dist ((G x)^[m] (W x)) (U x)) (𝓝 o)
      (𝓝 (dist ((G o)^[m] (W o)) (U o))) := (hc m).tendsto.dist hU.tendsto
  have ha := (continuousAt_id.prodMk hU).tendsto.eventually
    (hg (U o)).eventually_analyticAt
  filter_upwards [hf,ha,ball_mem_nhds o hr,hU.tendsto.eventually
    (ball_mem_nhds _ (half_pos hr)),hv.eventually_lt_const hm'] with x hx hxa hx₀ hx₁ hx₂
  have hi (z : E) (hz : ‖z-U x‖ < r/2) : (x,z) ∈ S := by
    apply hs
    rw [mem_ball,Prod.dist_eq]
    refine max_lt hx₀ ((dist_triangle _ (U x) _).trans_lt ?_)
    have hu : dist (U x) (U o) < r/2 := hx₁
    rw [← dist_eq_norm_sub] at hz
    linarith
  have hxc : ContinuousAt (G x) (U x) :=
    hxa.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl
  apply (tendsto_add_atTop_iff_nat m).mp
  simp only [Function.iterate_add_apply]
  refine tendsto_of_blocks hN hx hxc (block_attracts (r := r/2) ?_ ?_)
  · rw [← dist_eq_norm_sub]
    exact hx₂
  intro z hz
  have hy' : ‖U x-U x‖ < r/2 := by simpa using half_pos hr
  have hu := hb x _ _ (hi z hz) (hi _ hy')
  rwa [show (G x)^[N] (U x) = U x from Function.IsFixedPt.iterate hx N] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
