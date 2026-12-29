module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rapidity.Overlap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continue three-coordinate lattice smallness into a compact intersection with a uniform third disk. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Set Filter Metric
open Sharp.Rapidity (Row shared)
open scoped Topology

private def strip (r : ℝ) : Set ℂ := {z | |z.im| < r}

private theorem strip_open (r : ℝ) : IsOpen (strip r) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private theorem strip_convex (r : ℝ) : Convex ℝ (strip r) := by
  have he : strip r = {z : ℂ | -r < z.im} ∩ {z : ℂ | z.im < r} := by
    ext z
    change |z.im| < r ↔ -r < z.im ∧ z.im < r
    exact abs_lt
  rw [he]
  exact (convex_halfSpace_im_gt (-r)).inter (convex_halfSpace_im_lt r)

private def tube (p l r : ℝ) : Set ℂ := {z | l < z.re ∧ p * |z.im| < r}

private theorem tube_open (p l r : ℝ) : IsOpen (tube p l r) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_const.mul Complex.continuous_im.abs) continuous_const)

private theorem tube_convex {p : ℝ} (hp : 0 < p) (l r : ℝ) : Convex ℝ (tube p l r) := by
  have he : tube p l r = {z : ℂ | l < z.re} ∩ strip (r/p) := by
    ext z
    change (l < z.re ∧ p * |z.im| < r) ↔ (l < z.re ∧ |z.im| < r/p)
    rw [mul_comm p, ← lt_div_iff₀ hp]
  rw [he]
  exact (convex_halfSpace_re_gt l).inter (strip_convex (r/p))

private def tubeRow {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (K : Set ℂ) (hK : IsCompact K) (hsub : K ⊆ tube p l r) : Row where
  origin := a + ((⌈l⌉₊ + 1 : ℕ) : ℝ)
  width := 1
  pos := one_pos
  domain := tube p l r
  open_domain := tube_open p l r
  connected := (tube_convex hp l r).isPreconnected
  line := by
    intro x hx _
    have h : l < ((⌈l⌉₊ + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil l).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    simp only [tube, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, abs_zero, mul_zero]
    exact ⟨by linarith only [h, ha, hx], hr⟩
  target := K
  compact := hK
  inside := hsub

private def timeRow (r : ℝ) (hr : 0 < r) : Row where
  origin := 0
  width := 1/2
  pos := half_pos zero_lt_one
  domain := strip r
  open_domain := strip_open r
  connected := (strip_convex r).isPreconnected
  line := fun x _ _ => by simpa [strip] using hr
  target := closedBall 0 (r/2)
  compact := isCompact_closedBall _ _
  inside := by
    intro z hz
    have h : ‖z‖ ≤ r/2 := by simpa only [mem_closedBall, dist_zero_right] using hz
    exact ((Complex.abs_im_le_norm z).trans h).trans_lt (half_lt_self hr)

private theorem shifted_sample (X : Row) {a : ℝ} {M N : ℕ} (hX : X.origin = a + (M : ℝ))
    (hN : 0 < N) {z : ℂ} (hz : X.sample (N : ℝ) z) :
    ∃ j : ℕ, z = (a : ℂ) + (j : ℂ)/(N : ℂ) := by
  obtain ⟨j, _, _, rfl⟩ := hz
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨M*N+j, ?_⟩
  simp only [hX, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_inv,
    Nat.cast_add, Nat.cast_mul]
  rw [add_div, mul_div_cancel_right₀ _ hN', div_eq_mul_inv, add_assoc]

theorem overlap {p δ a b : ℝ} {K : Set (ℂ × ℂ)}
    (hp : 0 < p) (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) (hk : IsCompact K)
    (hku : ∀ q ∈ K, shared p q.1 q.2) :
    ∃ γ r : ℝ, 0 < γ ∧ 0 < r ∧ ∀ᶠ N : ℕ in atTop, ∀ f : ℂ → ℂ → ℂ → ℂ,
      (∀ z w s : ℂ → ℂ, Differentiable ℂ z → Differentiable ℂ w → Differentiable ℂ s →
        Differentiable ℂ (fun u => f (z u) (w u) (s u))) →
      (∀ z w s : ℂ, p*(|w.im|+|s.im|) ≤ z.re → p*(|z.im|+|s.im|) ≤ w.re → ‖f z w s‖ ≤ 2) →
      (∀ i j l : ℕ, 0 < l → (l : ℝ) ≤ (1/2)*(N : ℝ) →
        ‖f ((a : ℂ)+(i : ℂ)/N) ((b : ℂ)+(j : ℂ)/N) ((l : ℂ)/N)‖ ≤ Real.exp (-δ*(N : ℝ))) →
      ∀ q ∈ K, ∀ s : ℂ, ‖s‖ ≤ r → ‖f q.1 q.2 s‖ ≤ Real.exp (-γ*(N : ℝ)) := by
  let Entire (f : ℂ → ℂ → ℂ → ℂ) :=
    ∀ z w s : ℂ → ℂ, Differentiable ℂ z → Differentiable ℂ w → Differentiable ℂ s →
      Differentiable ℂ (fun u => f (z u) (w u) (s u))
  let Bound (f : ℂ → ℂ → ℂ → ℂ) :=
    ∀ z w s : ℂ, p*(|w.im|+|s.im|) ≤ z.re → p*(|z.im|+|s.im|) ≤ w.re → ‖f z w s‖ ≤ 2
  let Grid (N : ℕ) (f : ℂ → ℂ → ℂ → ℂ) :=
    ∀ i j l : ℕ, 0 < l → (l : ℝ) ≤ (1/2)*(N : ℝ) →
      ‖f ((a : ℂ)+(i : ℂ)/N) ((b : ℂ)+(j : ℂ)/N) ((l : ℂ)/N)‖ ≤ Real.exp (-δ*(N : ℝ))
  let Good (S : Set (ℂ × ℂ)) :=
    ∃ γ r : ℝ, 0 < γ ∧ 0 < r ∧ ∀ᶠ N : ℕ in atTop, ∀ f : ℂ → ℂ → ℂ → ℂ,
      Entire f → Bound f → Grid N f → ∀ q ∈ S, ∀ s : ℂ, ‖s‖ ≤ r → ‖f q.1 q.2 s‖ ≤ Real.exp (-γ*(N : ℝ))
  change Good K
  apply hk.induction_on (p := Good)
  · refine ⟨1, 1, one_pos, one_pos, .of_forall ?_⟩
    intro N f he hf hg q hq
    exact False.elim hq
  · intro S T hST hT
    obtain ⟨γ, r, hγ, hr, h⟩ := hT
    exact ⟨γ, r, hγ, hr, h.mono fun _ hN f he hf hg q hq s hs => hN f he hf hg q (hST hq) s hs⟩
  · intro S T hS hT
    obtain ⟨γ, r, hγ, hr, h₁⟩ := hS
    obtain ⟨η, s, hη, hs, h₂⟩ := hT
    refine ⟨min γ η, min r s, lt_min hγ hη, lt_min hr hs, ?_⟩
    filter_upwards [h₁, h₂] with N hN₁ hN₂ f he hf hg q hq z hz
    rcases hq with hq | hq
    · exact (hN₁ f he hf hg q hq z (hz.trans (min_le_left _ _))).trans
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg N)))
    · exact (hN₂ f he hf hg q hq z (hz.trans (min_le_right _ _))).trans
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg N)))
  · intro q hq
    let d := min (q.1.re - p*|q.2.im|) (q.2.re - p*|q.1.im|) / 2
    have hd₀ : 0 < min (q.1.re - p*|q.2.im|) (q.2.re - p*|q.1.im|) :=
      lt_min (sub_pos.mpr (hku q hq).1) (sub_pos.mpr (hku q hq).2)
    have hd : 0 < d := half_pos hd₀
    have hleft : p*|q.2.im| + d < q.1.re := by
      dsimp only [d]
      linarith only [hd₀, min_le_left (q.1.re - p*|q.2.im|) (q.2.re - p*|q.1.im|)]
    have hright : p*|q.1.im| + d < q.2.re := by
      dsimp only [d]
      linarith only [hd₀, min_le_right (q.1.re - p*|q.2.im|) (q.2.re - p*|q.1.im|)]
    obtain ⟨l, hl₁, hl₂⟩ := exists_between hleft
    obtain ⟨r, hr₁, hr₂⟩ := exists_between hright
    have hl : 0 < l-d := by linarith only [hl₁, mul_nonneg hp.le (abs_nonneg q.2.im)]
    have hr : 0 < r-d := by linarith only [hr₁, mul_nonneg hp.le (abs_nonneg q.1.im)]
    obtain ⟨α, hα, hx⟩ := Metric.isOpen_iff.mp (tube_open p l (r-d)) q.1
      ⟨hl₂, by linarith only [hr₁]⟩
    obtain ⟨β, hβ, hy⟩ := Metric.isOpen_iff.mp (tube_open p r (l-d)) q.2
      ⟨hr₂, by linarith only [hl₁]⟩
    let X := tubeRow hp ha l hr (closedBall q.1 (α/2)) (isCompact_closedBall _ _)
      ((closedBall_subset_ball (half_lt_self hα)).trans hx)
    let Y := tubeRow hp hb r hl (closedBall q.2 (β/2)) (isCompact_closedBall _ _)
      ((closedBall_subset_ball (half_lt_self hβ)).trans hy)
    let Z := timeRow (d/p) (div_pos hd hp)
    refine ⟨X.target ×ˢ Y.target, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
    · exact mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_self (half_pos hα), mem_ball_self (half_pos hβ)⟩)
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    obtain ⟨η, hη, hpair⟩ := X.pair Y hδ
    obtain ⟨γ, hγ, htime⟩ := Z.fast hη
    refine ⟨γ, (d/p)/2, hγ, by positivity, ?_⟩
    have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hcast.eventually hpair, hcast.eventually htime, eventually_gt_atTop (0 : ℕ)]
      with N hpairN htimeN hN f he hf hg u hu s hs
    have hBound (z : ℂ) (hz : z ∈ X.domain) (w : ℂ) (hw : w ∈ Y.domain)
        (τ : ℂ) (hτ : τ ∈ Z.domain) : ‖f z w τ‖ ≤ 2 := by
      change l < z.re ∧ p*|z.im| < r-d at hz
      change r < w.re ∧ p*|w.im| < l-d at hw
      change |τ.im| < d/p at hτ
      have hτ' : p*|τ.im| < d := by
        rw [mul_comm p]
        exact (lt_div_iff₀ hp).mp hτ
      exact hf z w τ (by linarith only [hz.1, hw.2, hτ'])
        (by linarith only [hz.2, hw.1, hτ'])
    have hEntireₛ : Differentiable ℂ (f u.1 u.2) :=
      he (fun _ => u.1) (fun _ => u.2) id (differentiable_const _) (differentiable_const _)
        differentiable_id
    refine htimeN (f u.1 u.2) hEntireₛ (hBound u.1 (X.inside hu.1) u.2 (Y.inside hu.2))
      ?_ s ?_
    · intro τ hτ
      have hτDom := Z.sample_domain (Nat.cast_pos.mpr hN) hτ
      obtain ⟨l₀, hl₀, hlN, hτeq⟩ := hτ
      have hτgrid : τ = (l₀ : ℂ)/(N : ℂ) := by
        rw [hτeq]
        simp only [Z, timeRow, Complex.ofReal_zero, zero_add, Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_inv, div_eq_mul_inv]
      refine hpairN (fun z w => f z w τ) (fun w =>
        he id (fun _ => w) (fun _ => τ) differentiable_id (differentiable_const _)
          (differentiable_const _)) (fun z =>
        he (fun _ => z) id (fun _ => τ) (differentiable_const _) differentiable_id
          (differentiable_const _)) (fun z hz w hw => hBound z hz w hw τ hτDom)
        ?_ u.1 hu.1 u.2 hu.2
      intro z hz w hw
      obtain ⟨i, rfl⟩ := shifted_sample X (M := ⌈l⌉₊+1) rfl hN hz
      obtain ⟨j, rfl⟩ := shifted_sample Y (M := ⌈r⌉₊+1) rfl hN hw
      rw [hτgrid]
      exact hg i j l₀ hl₀ hlN
    · change s ∈ closedBall 0 ((d/p)/2)
      simpa only [mem_closedBall, dist_zero_right] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
