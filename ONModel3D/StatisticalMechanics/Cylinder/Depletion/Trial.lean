module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Budget

/-! Sum the continuous level differences before integrating the path.
On the event of interest the normalizing first moment is positive.
The truncation level need not exceed the field scale. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open Sign (trial trial_add trial_const trial_const_mul trial_mono interaction
  interaction_symm interaction_nonneg axis first gap)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem trial_sum {κ : Type*} {A : I → I → ℝ} {c a : I → ℝ} {j : I}
    (hs : ∀ u v, A u v = A v u) (hj : first A c j a ≠ 0)
    (s : Finset κ) (F : κ → (I → ℝ) → ℝ) (hF : ∀ u, Continuous (F u)) :
    trial A c a j (fun y => ∑ u ∈ s, F u y) = ∑ u ∈ s, trial A c a j (F u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact trial_const hs hj 0
  | insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    rw [trial_add (hF _) (continuous_finsetSum _ fun k _ => hF k),ih]

variable [AddCommGroup I] {N : ℕ+} {β h τ ε δ C W : ℝ} {p : Site →+ I}
    {i j : I} {d n : ℕ} {σ : I → Spin N}

theorem gap_eq (hj : 0 < Sign.field β p h σ j) (τ : ℝ) (i : I) (n : ℕ) :
    gap β p h τ n i j σ =
      trial (interaction β p) (fun _ => h) |axis σ| j (variation β h (2*(τ*n)) p i n) := by
  let f (x y : Site) (a : I → ℝ) :=
    |height β h (2*(τ*n)) p i a x - height β h (2*(τ*n)) p i a y|
  have hf (x y : Site) : Continuous (f x y) :=
    ((continuous_height ..).sub (continuous_height ..)).abs
  have hs := interaction_symm β p
  have he := (field_pos hj).ne'
  symm
  refine (trial_sum hs he (Typical.cube n) (fun x a => ∑ y ∈ Typical.cube n, f x y a)
    (fun x => continuous_finsetSum _ fun y _ => hf x y)).trans ?_
  exact Finset.sum_congr rfl fun x _ => trial_sum hs he (Typical.cube n) (f x) (hf x)

theorem gap_le (hβ : 0 < β) (hh : 0 < h) (hτ : 0 < τ)
    (hp : Set.InjOn p (box (5*n) : Set Site)) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hC : d * C ≤ δ * n) (hδ : 0 < δ) (hε : 1000000*δ ≤ ε)
    (hj : 0 < Sign.field β p h σ j) (i : I) :
    gap β p h τ n i j σ ≤ (ε/2)*(n:ℝ)^7 + 250*(n:ℝ)^7 *
      trial (interaction β p) (fun _ => h) |axis σ| j (loss β (2*(τ*n)) n d p i δ C) := by
  let t := 2*(τ*n)
  have he := field_pos hj
  have hs := interaction_symm β p
  have hc := continuous_loss β t n d p i δ C
  have hh' : Continuous fun a => 250*(n:ℝ)^7 * loss β t n d p i δ C a := continuous_const.mul hc
  rw [gap_eq hj]
  refine (trial_mono (interaction_nonneg hβ.le p) (fun _ => hh.le) (axis_mem σ).1 he.le
    (continuous_variation β h t p i n)
    ((continuous_const (y := (ε/2)*(n:ℝ)^7)).fun_add hh') ?_).trans_eq ?_
  · exact fun _ ha ha' => budget hβ hh (show 0 ≤ t by unfold t; positivity) hp
      ⟨ha,ha'.trans (axis_mem σ).2⟩ hd hdn hC hδ hε i
  rw [trial_add continuous_const hh',trial_const hs he.ne',trial_const_mul _ hc]

theorem trigger (hβ : 0 < β) (hh : 0 < h) (hτ : 0 < τ)
    (hp : Set.InjOn p (box (5*n) : Set Site)) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hC : d * C ≤ δ * n) (hδ : 0 < δ) (hε : 1000000*δ ≤ ε)
    (hf : Real.exp (-W*n) ≤ Sign.field β p h σ j)
    (hg : ε*(n:ℝ)^7 < gap β p h τ n i j σ) :
    Real.exp (-W*n) * (ε/500) ≤ charge β p h j (loss β (2*(τ*n)) n d p i δ C) |axis σ| := by
  have hj := (Real.exp_pos _).trans_le hf
  have hh' := hg.trans_le (gap_le hβ hh hτ hp hd hdn hC hδ hε hj i)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hd.trans hdn)
  have hε' : 0 < ε := (mul_pos (by norm_num : (0:ℝ) < 1000000) hδ).trans_le hε
  rw [charge_eq hj]
  refine mul_le_mul hf ?_ (by positivity) hj.le
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^7 by positivity)
  linarith only [hh']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
