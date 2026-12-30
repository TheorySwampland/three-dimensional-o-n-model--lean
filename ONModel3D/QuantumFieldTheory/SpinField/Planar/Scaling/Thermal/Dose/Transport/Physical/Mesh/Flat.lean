module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Centre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! A late table with small downward slope is nearly constant on at
least one subinterval of every sufficiently long interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh

open Equator
open Filter Set
open scoped Topology

private theorem rise {B δ : ℝ} (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ B)
    {N : ℕ} (hn : 2 * B < N * δ) : ∃ j < N, f (j+1) - f j ≤ δ := by
  by_contra! h
  have hr (j : ℕ) (hj : j ≤ N) : f 0 + j * δ ≤ f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [ih (Nat.le_of_succ_le hj),h j hj]
  linarith only [hr N le_rfl,(abs_le.mp (hf N)).2,(abs_le.mp (hf 0)).1,hn]

private theorem short {M : ℝ → ℝ} {T L e B δ s : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hδ : 0 < δ) (he : e * L ≤ δ) (hn : 2 * B < N * δ)
    (hs : T ≤ s) (hM : ∀ u ≥ s, |M u| ≤ B)
    (hd : ∀ u v : ℝ, T ≤ u → u ≤ v → Window.Slope M u v e) :
    ∃ t ∈ Icc s (s + 2 * L * N), ∃ q ∈ Icc (-B) B,
      ∀ u : ℝ, |u - t| ≤ L → |M u - q| ≤ 3 * δ := by
  let w (j : ℕ) := s + 2 * L * j
  have h2 := mul_nonneg two_pos.le hL
  have hw (j) : s ≤ w j := le_add_of_nonneg_right (mul_nonneg h2 (Nat.cast_nonneg _))
  obtain ⟨j,hj,hb⟩ := rise (fun j => M (w j)) (fun j => hM _ (hw j)) hn
  have hj' : w j + 2 * L = w (j+1) := by unfold w; rw [Nat.cast_add,Nat.cast_one]; ring
  have hw' : w (j+1) ≤ w N := add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) h2) _
  have hloss (x y : ℝ) (hx : w j ≤ x) (hy : y ≤ w (j+1)) (hxy : x ≤ y) : M x - M y ≤ 2 * δ := by
    have h := hd x y (hs.trans ((hw j).trans hx)) hxy
    refine (h.loss (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy).trans ?_
    rcases le_total e 0 with hh | hh
    · exact (mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hxy)).trans (by linarith only [hδ])
    have hlen : y - x ≤ 2 * L := by linarith only [hx,hy,hj']
    exact (mul_le_mul_of_nonneg_left hlen hh).trans (by linarith only [he])
  refine ⟨w j + L,⟨(hw j).trans (le_add_of_nonneg_right hL),le_trans ?_ hw'⟩,
    M (w j),abs_le.mp (hM _ (hw j)),fun u hu => ?_⟩
  · linarith only [hL,hj']
  · obtain ⟨hl,hr⟩ := abs_le.mp hu
    have ha : w j ≤ u := by linarith only [hl]
    have hc : u ≤ w (j+1) := by linarith only [hr,hj']
    exact abs_le.mpr ⟨by linarith only [hloss _ _ le_rfl hc ha,hδ],
      by linarith only [hloss _ _ ha le_rfl hc,hb]⟩

variable {M : ℕ → ℝ → ℝ} {T L e w : ℕ → ℝ} {D : ℝ}

/-- It suffices that the law can be visited for arbitrarily long intervals
inside each neighborhood of a countable basis. -/
theorem centre {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {x : X}
    (hb : Equator.Quiet.Bounded M) (ht : Window.Transport M T w D) (hs : Tables M T L e)
    (V : ℕ → Set ℝ) (hV : ∀ t : ℕ → ℝ, (∀ i, t i ∈ V i) → Tendsto (Y ∘ t) atTop (𝓝 x))
    (hv : ∀ i : ℕ, ∀ a b : ℝ, ∃ s ≥ a, Icc s (s + b) ⊆ V i) :
    x ∈ Equator.Quiet.centres Y M T L := by
  obtain ⟨B,hB⟩ := hb.uniform ht
  obtain ⟨ε,_,hε,hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hsel (i : ℕ) : ∃ k ≥ i, ∃ t ≥ (i : ℝ), ∃ q ∈ Icc (-B) B,
      T k + 2 * L k ≤ t ∧ t ∈ V i ∧ ∀ u : ℝ, |u - t| ≤ L k → |M k u - q| < ε i := by
    let δ := ε i / 4
    have hδ : 0 < δ := div_pos (hε i) (by norm_num)
    obtain ⟨N,hn⟩ := exists_nat_gt (2 * B / δ)
    obtain ⟨k,hki,hk,hb',hL,he⟩ := ((eventually_ge_atTop i).and (hs.slope.and
      (hB.and ((hs.large.eventually_ge_atTop 0).and (hs.small.eventually_lt_const hδ))))).exists
    obtain ⟨A,hA⟩ := eventually_atTop.mp hb'
    obtain ⟨s,hst,hsV⟩ := hv i (max A (max (i : ℝ) (T k + 2 * L k))) (2 * L k * N)
    obtain ⟨hA',hm⟩ := max_le_iff.mp hst
    obtain ⟨hi,hT⟩ := max_le_iff.mp hm
    obtain ⟨t,hv,q,hq,hf⟩ := short hL hδ he.le ((div_lt_iff₀ hδ).mp hn)
      (show T k ≤ s by linarith only [hL,hT]) (fun u hu => hA u (hA'.trans hu)) hk
    refine ⟨k,hki,t,hi.trans hv.1,q,hq,hT.trans hv.1,hsV hv,fun u hu => (hf u hu).trans_lt ?_⟩
    unfold δ
    linarith only [hε i]
  choose k hk t htt q hq hl hy hw using hsel
  obtain ⟨v,_,j,hj,hjq⟩ := isCompact_Icc.tendsto_subseq hq
  have hj' := hj.tendsto_atTop
  refine ⟨k ∘ j,t ∘ j,v,(tendsto_atTop_mono hk tendsto_id).comp hj',
    (tendsto_atTop_mono htt tendsto_natCast_atTop_atTop).comp hj',
    Eventually.of_forall (fun i => hl (j i)),?_,(hV t hy).comp hj'⟩
  intro r hr
  filter_upwards [(hz.comp hj').eventually_lt_const (half_pos hr),
    Metric.tendsto_nhds.mp hjq _ (half_pos hr)] with i he hd u hu
  rw [Real.dist_eq] at hd
  exact (abs_sub_le _ (q (j i)) _).trans_lt
    ((add_lt_add ((hw (j i) u hu).trans he) hd).trans_eq (add_halves r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
