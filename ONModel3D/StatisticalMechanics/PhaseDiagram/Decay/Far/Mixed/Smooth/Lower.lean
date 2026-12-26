module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Smooth.Quartic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Moment.Hard
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.First

/-! Smoothed labels against two outer windows. The one-window masses are large by
the deficit estimate. The middle coefficient of the quartic therefore contributes
six, up to the error of the responses and the deficits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Duration (two unit)
open Graph.State (deficit mass)
open Constant (soft leaf)
open Ratio.Far (seed seed_nonneg sum_seed)
open Backward (Paired response_close)
open Backward.Double (free_two quiet_lower quiet_near two_source)
open Combine (IsShell)

variable {U W : Window} {e C : ℝ} {m w : ℕ}

/-- The two facts used to insert one copy of a smooth pair. -/
def Light (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (e : ℝ) (V f : Window) : Prop :=
  1 - e ≤ two i j ν f V ∧ deficit i j ν V f f ≤ e ^ 2 / 3

theorem Light.insert (h : BoundaryState β ν) (hij : i ≠ j) (he : 0 < e) (he1 : e ≤ 1 / 2)
    (hW : 0 ≤ W) {f : Window} (hf : 0 ≤ f) (hl : Light i j ν e W f)
    {P : Multiset Window} (hP : ∀ g ∈ P, 0 ≤ g) (hc : P.card ≤ 2) :
    (1 - 2 * e) ^ 2 * mass i j ν W P ≤ mass i j ν W (f ::ₘ f ::ₘ P) := by
  have h1 : e ≤ two i j ν f W := by linarith [hl.1]
  have h2 : (P.card + 1) * deficit i j ν W f f ≤ e ^ 2 := by
    have h3 : (P.card : ℝ) + 1 ≤ 3 := by exact_mod_cast (by omega : P.card + 1 ≤ 3)
    calc _ ≤ 3 * (e ^ 2 / 3) := mul_le_mul_of_nonneg_left hl.2 (by positivity)
            |>.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 2 * e) (by linarith [hl.1] :
      1 - 2 * e ≤ two i j ν f W - e) 2) (Backward.mass_nonneg h hij hW hP)).trans
        (free_two h hij hW hf hP he.le h2 h1)

theorem Light.four (h : BoundaryState β ν) (hij : i ≠ j) (he : 0 < e) (he1 : e ≤ 1 / 2)
    (hW : 0 ≤ W) {f g : Window} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h1 : Light i j ν e W f) (h2 : Light i j ν e W g) :
    (1 - 2 * e) ^ 4 ≤ mass i j ν W {f, f, g, g} := by
  have h3 := h2.insert h hij he he1 hW hg (P := 0) (by simp) (by simp)
  rw [Backward.mass_zero, mul_one, Multiset.cons_zero] at h3
  rw [show (1 - 2 * e) ^ 4 = (1 - 2 * e) ^ 2 * (1 - 2 * e) ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans
    (h1.insert h hij he he1 hW hf (P := {g, g}) (by simp [hg]) (by simp))

theorem light_share (h : BoundaryState β ν) (hij : i ≠ j) (he : 0 < e) (he1 : e ≤ 1 / 2)
    (hU : 0 ≤ U) (hW : 0 ≤ W) {f g : Window} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h1 : Light i j ν e U f) (h2 : Light i j ν e U g)
    (h3 : Light i j ν e W f) (h4 : Light i j ν e W g) :
    6 - 48 * e ≤ share i j ν {f, f, g, g} U W 2 := by
  have ha := h1.four h hij he he1 hU hf hg h2
  have hb := h3.four h hij he he1 hW hf hg h4
  have hs : 0 ≤ (1 - 2 * e) ^ 4 := by positivity
  have ht := Real.le_sqrt_of_sq_le (show ((1 - 2 * e) ^ 4) ^ 2 ≤ _ from
    (sq _).trans_le (mul_le_mul ha hb hs (hs.trans ha)))
  have h5 := one_add_mul_le_pow (a := -(2 * e)) (by linarith) 4
  rw [← sub_eq_add_neg] at h5
  push_cast at h5
  exact (show 6 - 48 * e ≤ 6 * √(mass i j ν U {f, f, g, g} * mass i j ν W {f, f, g, g})
    by linarith).trans (share_middle h hij (by simp [hf, hg]) rfl hU hW)

theorem soft_lower (h : BoundaryState β ν) (hij : i ≠ j) (he : 0 < e) (he1 : e ≤ 1 / 2)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hl : ∀ x ∈ box (2 ^ m), Light i j ν e U (leaf m w x) ∧ Light i j ν e W (leaf m w x)) :
    6 - 48 * e ≤ weigh i j ν U W 0 (fun σ => soft i j m w σ ^ 2) := by
  rw [soft, weigh_square h hij]
  set p := seed (2 ^ m)
  set B := box (2 ^ m)
  have hp : ∑ x ∈ B, p x = 1 := sum_seed subset_rfl
  calc 6 - 48 * e = ∑ x ∈ B, ∑ y ∈ B, p x * p y * (6 - 48 * e) := by
        simp only [← sum_mul, ← mul_sum, hp, mul_one, one_mul]
    _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun x hx => ?_
        rw [mul_sum]
        refine sum_le_sum fun y hy => ?_
        have h1 := light_share h hij he he1 hU hW (Constant.leaf_nonneg m w x)
          (Constant.leaf_nonneg m w y) (hl x hx).1 (hl y hy).1 (hl x hx).2 (hl y hy).2
        refine (mul_le_mul_of_nonneg_left h1
          (mul_nonneg (seed_nonneg _ x) (seed_nonneg _ y))).trans_eq ?_
        rw [share, show Multiset.replicate 2 W + Multiset.replicate (4 - 2) U = tail U W 0 by
          simp only [tail, show 4 - 2 = 2 by rfl, show 0 + 2 = 2 by rfl, Multiset.replicate_succ,
            Multiset.replicate_zero, Multiset.cons_add, zero_add]]
        norm_num [p, Nat.factorial, Multiset.insert_eq_cons]
        ring

/-- Ordinary responses are close to one for every translate of every smoothing
width, once the shell is far enough. -/
theorem leaf_response (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (C : ℝ) (he : 0 < e) :
    ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M, ∀ U, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) U →
      ∀ w : ℕ, ∀ x ∈ box (2 ^ m), |two i j ν (leaf m w x) U - 1| ≤ e := by
  obtain ⟨M, m₀, hM⟩ := response_close h hij (Frame.newtonian hN h hij hq) (1 / 8) C
    (by norm_num : (0 : ℝ) < 1 / 16) 4 he
  refine ⟨M, m₀, fun m hm n hn U hU w x hx => two_source (Constant.leaf_source hx) fun y hy =>
    (hM m hm n hn U hU y ?_).1⟩
  have h1 := (Constant.leaf_source (w := w) hx).support hy
  have h2 := Tensor.norm_point_le (L := 2) (Nat.two_pow_pos m) (x := y)
    (by rw [mul_comm, ← pow_succ]; exact h1)
  norm_num at h2
  exact h2

/-- The smoothed lower bound on sufficiently late still intervals. The lower
bound on the core separation is chosen independently of the smoothing width. -/
theorem soft_paired (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (C : ℝ) (he : 0 < e) (he1 : e ≤ 1 / 2) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∀ U, IsCore i j ν (1 / 16) (1 / 8) C Q U →
      ∀ k : ℕ, Paired i j ν fun m n => ∀ W, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W →
        6 - 48 * e ≤ weigh i j ν (U m) W 0 (fun σ => soft i j m (1000 * 2 ^ k) σ ^ 2) := by
  obtain ⟨M, m₀, hr⟩ := leaf_response hN h hij hq C he
  obtain ⟨Q₀, hnear⟩ := quiet_near hN h hij hq C (K := e ^ 2 / 3) (by positivity)
  refine ⟨Q₀ + M, fun Q hQ U hU k => ?_⟩
  obtain ⟨κ, hκ, M₁, m₁, hfar⟩ := quiet_lower hN h hij hq (b := 1 / 8) (C := C)
    (by norm_num : (0 : ℝ) < 1 / 16) k 1 (K := e ^ 2 / 3) (by positivity)
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (hU.2.and (hnear Q (by omega) k))
  refine ⟨1, one_pos, κ, hκ, M + M₁, m₀ + m₁ + m₂ + k, fun m hm n hn hs _ W hW => ?_⟩
  obtain ⟨hu, hnear⟩ := hm₂ m (by omega)
  have hd : 2 ^ m / (1000 * 2 ^ k) = 2 ^ (m - k) / 1000 := by
    rw [mul_comm, ← Nat.div_div_eq_div_mul, Nat.pow_div (by omega) two_pos]
  refine soft_lower h hij he he1 hu.nonneg hW.nonneg fun x hx => ?_
  have h1 := (abs_le.mp (hr m (by omega) (m + Q) (by omega) _ hu (1000 * 2 ^ k) x hx)).1
  have h2 := (abs_le.mp (hr m (by omega) n (by omega) _ hW (1000 * 2 ^ k) x hx)).1
  refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
  · rw [leaf, hd]
    exact hnear _ hu x hx
  · rw [leaf, hd]
    exact hfar m (by omega) n (by omega) hs _ hW x (by rwa [one_mul])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
