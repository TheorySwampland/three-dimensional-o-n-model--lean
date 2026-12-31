module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap.Limit
import Mathlib.Topology.Order.IsLUB

/-! Suppose every strict exponential bound fails. Select the nth large
record with a weight tending to one. Increasing the weight keeps a
record at the same index, so the coarse estimate holds for all these
tests, and every fixed finer estimate holds on a tail. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap

open Filter Line
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℕ → Row E} {s : Rate} {J : ℕ → ℕ} {test : ℕ → E → Prop}

private theorem raise {r : Row E} {V : E} {k : ℕ} {a d : Rate}
    (h : r.Record a V k) (hl : 1 ≤ a.q^k * r.error V k)
    (ht : a.t = d.t) (hq : a.q ≤ d.q) :
    r.Record d V k ∧ 1 ≤ d.q^k * r.error V k := by
  have he := r.error_nonneg V k
  refine ⟨?_,hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.q_pos.le hq k) he)⟩
  intro l hn hk
  rw [← ht] at hn
  have hz := (h.bound hn hk).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.q_pos.le hq (k-l)) he)
  refine (mul_le_mul_of_nonneg_left hz (pow_pos d.q_pos l).le).trans_eq ?_
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk]

/-- A common decay rate follows even though the compactness hypothesis
allows each limiting channel to have its own spectral gap. -/
theorem Input.error (h : Input R s J test) :
    ∃ q ∈ Set.Ioc 1 s.q, ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ V, test i V →
      ∀ k, s.t ≤ k → k ≤ J i → q^k * (R i).error V k ≤ K := by
  by_contra hn
  obtain ⟨u,_,hu,hlim⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  let t (n : ℕ) := min (u n) s.q
  have ht (n : ℕ) : 1 < t n := lt_min (hu n) s.extra
  have ht' (n : ℕ) : t n ≤ s.q := min_le_right ..
  let a (n : ℕ) := rate s (t n) (ht n)
  have pick (n : ℕ) :
      ∃ (i k : ℕ) (V : E), n ≤ i ∧ n ≤ k ∧ (s.t ≤ k ∧ k ≤ J i) ∧
        (R i).History s (J i) ∧ test i V ∧ ‖V‖ ≤ s.M ∧
        (R i).Record (a n) V k ∧ 1 ≤ (a n).q^k * (R i).error V k := by
    let K := max 1 ((s.B*t n)^n * (2*s.M) / s.c)
    have hp : 0 < K := zero_lt_one.trans_le (le_max_left ..)
    have hf : ∃ᶠ i in atTop, ¬ ∀ V, test i V → ∀ k, s.t ≤ k → k ≤ J i →
        t n^k * (R i).error V k ≤ K :=
      not_eventually.mp fun he => hn ⟨t n,⟨ht n,ht' n⟩,K,hp,he⟩
    obtain ⟨i,hw,hi,hr,hv⟩ :=
      (hf.and_eventually ((eventually_ge_atTop n).and (h.history.and h.norm))).exists
    push Not at hw
    obtain ⟨V,hV,k,hs,hk,hlarge⟩ := hw
    have ha : (R i).History (a n) (J i) := hr
    obtain ⟨j,hj,hj',hb,hd,hm⟩ := ha.select hs hk (hv V hV) n hlarge
    exact ⟨i,j,V,hi,hb,⟨hj,hj'.trans hk⟩,hr,hV,hv V hV,hd,hm⟩
  choose i k V hi hk hl hh hg hv hr hm using pick
  have hc (n : ℕ) := raise (d := s) (hr n) (hm n) rfl (ht' n)
  let r : Run R s J test :=
    ⟨i,k,V,tendsto_atTop_mono hi tendsto_id,tendsto_atTop_mono hk tendsto_id,
      hl,hh,hg,hv,fun n => (hc n).1,fun n => (hc n).2⟩
  have hs : Stable r := by
    intro q hq
    filter_upwards [hlim.eventually_le_const hq] with n hn'
    exact raise (d := rate s q hq) (hr n) (hm n) rfl ((min_le_left ..).trans hn')
  exact hs.exclude h.reference h.extracts

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap
