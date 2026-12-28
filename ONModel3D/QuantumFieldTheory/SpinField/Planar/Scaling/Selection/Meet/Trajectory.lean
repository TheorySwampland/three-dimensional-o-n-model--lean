module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Tactic.Linarith

/-! A single long-window formal trajectory and the actual two-visit
detector formula. Choose the coefficients using only the base trajectory.
The comparison at fixed layers has a sharp two-variable error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory

open Asymptotics Green Resolvent Real Filter Finset
open scoped Topology

variable {ι H G X E F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {a δ : ι → ℝ} {n : ι → ℕ} {L R : H →L[ℝ] G}
    {P : H →L[ℝ] X} {ρ K : ℝ} {U V : ι → ℤ → H →L[ℝ] G}
    {W : ι → X × Sequence G →L[ℝ] Sequence H}
    {q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G}
    {x : ι → ℤ → H} {y : ι → X}
    {p : ι → FormalMultilinearSeries ℝ X (Sequence H)}

def deviation (l : Filter ι) (a : ι → ℝ) (x : ι → ℤ → H)
    (p : ι → FormalMultilinearSeries ℝ X (Sequence H)) (y : ι → X) (m : ℕ)
    (i : Position l a) := size (difference x p y m) i

def defect (l : Filter ι) (a : ι → ℝ) (U V : ι → ℤ → H →L[ℝ] G)
    (x : ι → ℤ → H) (p : ι → FormalMultilinearSeries ℝ X (Sequence H))
    (y : ι → X) (m : ℕ) (i : Position l a) := size (action U V (difference x p y m)) i

/-- All tests and local equations for the comparison are consequences
of the original linearization and the real one-step updates. -/
theorem Solution.system (h : Solution l P n U V W ρ)
    (B : Trichotomy E F L R P ρ K) (hK : 0 < K) (hL : ‖R‖+‖L‖ ≤ K)
    (ha : PositiveScale l a) (hn : Large l a n) (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    (hq : Growth l q) (h₀ : ∀ s i, q s i 0 = 0) (h₁ : ∀ s i, q s i 1 = 0)
    (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hp : ∀ m : ℕ, (fun s => P (x s 0) - y s) =O[l] rate a (m+1))
    (hx : ∀ i : Position l a, Input l a (fun s => x s (i.val s)))
    (hu : Updates l a U V x q) :
    System H G X X (H × H) G l a (deviation l a x (response W n q) y)
      (defect l a U V x (response W n q) y) := by
  have hg := h.growth hq h₁
  have hz := response_zero h₀ W n
  filter_upwards [eventually_ge_atTop 1] with m hm
  constructor
  · have hc : (fun s => P (difference x (response W n q) y m s 0)) =O[l] rate a (m+1) := by
      refine IsBigO.trans ?_ (hp m)
      apply IsBigO.of_bound 1
      filter_upwards [h.center h₁ y hm] with s hs
      rw [one_mul,difference,map_sub,hs]
    exact estimates B h.positive hK hL ha hn hd he (small ha hy hx hg hz m) hc
  · intro i
    apply Trajectory.equation ha hy hx hg hz hq h₁ hu i
    filter_upwards [h.step h₁, hn.inside ha i] with s hs hi
    exact hs _ hi

/-- At every large fixed degree use only finitely many windows of
increasing width, even if the actual and the formal chain are defined
on a much larger common segment. -/
theorem accurate (ha : PositiveScale l a)
    (h : System H G X X (H × H) G l a (deviation l a x p y) (defect l a U V x p y)) :
    ∀ᶠ m in atTop, ∀ i : Position l a,
      (fun s => difference x p y m s (i.val s)) =O[l] fun s => a s ^ m := by
  filter_upwards [h.interior ha] with m hm
  intro i
  refine IsBigO.trans ?_ (hm.bound ha i)
  exact IsBigO.of_norm_le fun _ => le_rfl

/-- A fixed locus has no loss of a fractional power. In particular
this can be used for the two adjacent readings at zero and one. -/
theorem fixed {w : ι → ℝ} {N M : ℕ}
    (hs : Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hN : 0 < N) (hM : N ≤ M)
    (hp : Growth l (fun s => layer (p s)))
    (h : System H G X X (H × H) G l (scale y w M)
      (deviation l (scale y w M) x p y) (defect l (scale y w M) U V x p y))
    (i : ℤ) (k : ℕ) :
    (fun s => jet (fun t => layer (p t) i) k y s - x s i) =O[l] error y w k N := by
  have ha := hs.positive hw (hN.trans_le hM)
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop (k+1)).and (accurate ha h)).exists
  apply (hp.fixed i).lower hs hM hm (Nat.le_of_succ_le hm)
  refine IsBigO.trans ?_ (he (Position.fixed ha i))
  apply IsBigO.of_bound 1
  filter_upwards with s
  rw [one_mul,layer_jet p m y s (fun _ => i)]
  exact (norm_sub_rev _ _).le

theorem lower (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hp : Growth l (fun s => layer (p s)))
    (h : System H G X X (H × H) G l a (deviation l a x p y) (defect l a U V x p y))
    (k : ℕ) (i : Position l a) :
    (fun s => difference x p y k s (i.val s)) =O[l] rate a (k+1/2) := by
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop (k+1)).and (accurate ha h)).exists
  have hmk : (k:ℝ)+1 ≤ m := by exact_mod_cast hm
  obtain ⟨D,hD,hd⟩ := i.size
  let b := fun s => layer (p s) (i.val s)
  have hc : Controlled l a b := hp.moving ha hD hd
  have h₁ : (fun s => jet b m y s - jet b k y s) =O[l] rate a (k+1/2) := by
    have hs : (fun s => ∑ j ∈ Ico (k+1) (m+1), term b j y s) =O[l] rate a (k+1/2) := by
      refine IsBigO.fun_sum (A := fun j => term b j y) fun j hj => ?_
      have hj' : (k:ℝ)+1 ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
      exact (Green.diagonal (hc j) ha hy (by norm_num : (0:ℝ)<1/2)).trans
        (rate_mono ha (b := (k:ℝ)+1/2) (by linarith only [hj']))
    exact hs.congr_left fun s => sum_Ico_eq_sub (fun j => term b j y s) (by omega)
  have h₂ : (fun s => a s ^ m) =O[l] rate a (m:ℝ) :=
    ((scale_rate ha).pow m).congr_right fun s => by rw [rate_pow,one_mul]
  refine (((he i).trans (h₂.trans (rate_mono ha (b := (k:ℝ)+1/2) (by linarith only [hmk])))).add h₁).congr_left ?_
  intro s
  unfold b
  rw [difference,difference,layer_jet,layer_jet,sub_add_sub_cancel]

/-- The half-power margin holds on the *whole* interior window,
including a maximizing position that can vary with the visit. -/
theorem uniform (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hp : Growth l (fun s => layer (p s)))
    (h : System H G X X (H × H) G l a (deviation l a x p y) (defect l a U V x p y))
    (k D : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ depth a D s →
      ‖x s i - jet p k y s i‖ ≤ C*rate a (k+1/2) s := by
  obtain ⟨i,hi⟩ := maximum ha D (difference x p y k)
  obtain ⟨C,hC,hb⟩ := (lower ha hy hp h k i).exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hb.bound] with s hs
  rw [Real.norm_of_nonneg (rate_pos _ _ _).le] at hs
  exact fun j hj => ((hi s).2 j hj).trans hs

/-- Choose the actual expansion **before** specifying the second
trajectory, the displacement scale, the power of the speed in that
scale or the final truncation order. -/
theorem comparison [CompleteSpace X] [CompleteSpace G]
    {B : Trichotomy E F L R P ρ K} (h : SplitRight B)
    (hρ : 0 < ρ) (hK : 0 < K) (hL : ‖R‖+‖L‖ ≤ K)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    (hq : Growth l q) (h₀ : ∀ s i, q s i 0 = 0) (h₁ : ∀ s i, q s i 1 = 0) :
    ∃ p : ι → FormalMultilinearSeries ℝ X (Sequence H),
      Growth l (fun s => layer (p s)) ∧ (∀ s, p s 0 = 0) ∧
      (∀ y : ι → X, ∀ m : ℕ, 1 ≤ m → ∀ᶠ s in l, P (jet p m y s 0) = y s) ∧
      ∀ (a : ι → ℝ) (x : ι → ℤ → H) (y : ι → X),
        PositiveScale l a → Large l a n → (∀ᶠ s in l, ‖y s‖ ≤ a s) →
        (∀ m : ℕ, (fun s => P (x s 0) - y s) =O[l] rate a (m+1)) →
        (∀ i : Position l a, Input l a (fun s => x s (i.val s))) → Updates l a U V x q →
        System H G X X (H × H) G l a (deviation l a x p y) (defect l a U V x p y) := by
  obtain ⟨W,hW⟩ := inverse h.modes hρ hK.le hd he
  exact ⟨response W n q,hW.growth hq h₁,response_zero h₀ W n,
    fun y _ hm => hW.center h₁ y hm,
    fun _ _ _ ha hn => hW.system B hK hL ha hn hd he hq h₀ h₁⟩

/-- Difference between adjacent detector readings in one chart. -/
def step (P : H →L[ℝ] X) (p : ι → FormalMultilinearSeries ℝ X (Sequence H)) (s : ι) :=
  P.compFormalMultilinearSeries (layer (p s) 1) -
    P.compFormalMultilinearSeries (layer (p s) 0)

theorem step_bounded (hp : Growth l (fun s => layer (p s))) (P : H →L[ℝ] X) :
    BoundedCoeff l (step P p) := by
  intro k
  have h (i : ℤ) :
      (fun s => P.compFormalMultilinearSeries (layer (p s) i) k) =O[l] fun _ => (1:ℝ) :=
    (IsBigO.of_norm_le fun s => P.norm_compContinuousMultilinearMap_le (layer (p s) i k)).trans
      ((hp.fixed i k).norm_left.const_mul_left ‖P‖)
  exact (h 1).sub (h 0)

theorem step_jet (P : H →L[ℝ] X) (p : ι → FormalMultilinearSeries ℝ X (Sequence H))
    (k : ℕ) (y : ι → X) (s : ι) :
    jet (step P p) k y s = P (jet p k y s 1) - P (jet p k y s 0) := by
  change jet (step P p) k y s = P (atLayer H 1 (jet p k y s)) - P (atLayer H 0 (jet p k y s))
  simp only [step,jet_eq_sum,term,FormalMultilinearSeries.sub_apply,_root_.sub_apply,
    ContinuousLinearMap.compFormalMultilinearSeries_apply',layer,sum_sub_distrib,map_sum]

/-- An actual one-step difference at two visits. The readings can
themselves have a separate error from the trajectory comparison. -/
theorem change {w : ι → ℝ} {N M : ℕ} {u : ι → X}
    (hs : Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hN : 0 < N) (hM : N ≤ M)
    (hp : Growth l (fun s => layer (p s)))
    (h : System H G X X (H × H) G l (scale y w M)
      (deviation l (scale y w M) x p y) (defect l (scale y w M) U V x p y))
    (k : ℕ)
    (ht : (fun s => P (x s 1) - P (x s 0) - u s) =O[l] error y w k N) :
    (fun s => jet (step P p) k y s - u s) =O[l] error y w k N := by
  have hb (i : ℤ) :
      (fun s => P (jet p k y s i) - P (x s i)) =O[l] error y w k N := by
    have he := fixed hs hw hN hM hp h i k
    exact ((P.isBigO_comp _ l).trans he).congr_left fun s =>
      by rw [map_sub,layer_jet p k y s (fun _ => i)]
  refine (((hb 1).sub (hb 0)).add ht).congr_left ?_
  intro s
  rw [step_jet,sub_sub_sub_comm,sub_add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory
