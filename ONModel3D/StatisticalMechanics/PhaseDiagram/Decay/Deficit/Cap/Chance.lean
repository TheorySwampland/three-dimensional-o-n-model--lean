module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Band
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Energy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Doob
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Sort

/-! Finite union and moment bounds for the simultaneous estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Schatten

open Table.Partition (size size_nonneg size_sum size_const_mul)

variable {W ι : Type} [Fintype W] {T : Schatten.Tree W} {P Q : W → Prop} {a b : ℝ}

open scoped Classical in
/-- Indicator for failure. -/
def miss (P : W → Prop) (ω : W) : ℝ := if P ω then 0 else 1

/-- The assertion holds outside an event of mass at most `a`. -/
def Usually (T : Schatten.Tree W) (P : W → Prop) (a : ℝ) : Prop :=
  T.mean (miss P) ≤ a

omit [Fintype W] in
theorem miss_pos (P : W → Prop) (ω : W) : 0 ≤ miss P ω := by unfold miss; split_ifs <;> norm_num

omit [Fintype W] in
theorem miss_eq (P : W → Prop) (ω : W) : miss P ω = 0 ∨ miss P ω = 1 := by
  unfold miss; split_ifs <;> simp

omit [Fintype W] in
theorem miss_zero (P : W → Prop) (ω : W) : miss P ω = 0 ↔ P ω := by
  unfold miss; split_ifs <;> simp_all

theorem Usually.imp (h : Usually T P a) (he : ∀ ω, P ω → Q ω) : Usually T Q a := by
  refine le_trans (Tree.mean_mono fun ω => ?_) h
  by_cases hω : P ω
  · rw [(miss_zero _ _).mpr (he ω hω)]; exact miss_pos _ _
  exact (miss_eq Q ω).elim (fun k => k.trans_le (miss_pos _ _)) fun k => by rw [k]; simp [miss,hω]

theorem Usually.mono (h : Usually T P a) (he : a ≤ b) : Usually T P b := le_trans h he

theorem Usually.and (h : Usually T P a) (h' : Usually T Q b) :
    Usually T (fun ω => P ω ∧ Q ω) (a+b) := by
  unfold Usually at *
  refine le_trans ?_ (add_le_add h h')
  rw [← T.mean_add]
  exact Tree.mean_mono fun ω => by
    by_cases h₁ : P ω <;> by_cases h₂ : Q ω <;> norm_num [miss,h₁,h₂]

theorem Usually.all {s : Finset ι} {F : ι → W → Prop} {b : ι → ℝ}
    (h : ∀ i ∈ s, Usually T (F i) (b i)) :
    Usually T (fun ω => ∀ i ∈ s, F i ω) (∑ i ∈ s, b i) := by
  classical
  unfold Usually at *
  refine le_trans ?_ (sum_le_sum h)
  rw [← T.mean_sum s (fun i => miss (F i))]
  refine Tree.mean_mono fun ω => ?_
  have h₀ : ∀ i ∈ s, 0 ≤ miss (F i) ω := fun _ _ => miss_pos _ _
  by_cases he : ∀ i ∈ s, F i ω
  · simpa only [miss,ite_eq_left he] using sum_nonneg h₀
  have hh := he
  push Not at hh
  obtain ⟨i,hi,hf⟩ := hh
  refine le_trans ?_ (single_le_sum h₀ hi)
  simp [miss,he,hf]

theorem Usually.univ [Fintype ι] {F : ι → W → Prop} {b : ι → ℝ}
    (h : ∀ i, Usually T (F i) (b i)) :
    Usually T (fun ω => ∀ i, F i ω) (∑ i, b i) := by
  simpa only [mem_univ,forall_const] using Usually.all (s := Finset.univ) fun i _ => h i

theorem Usually.each [Fintype ι] {F : ι → W → Prop} (h : ∀ i, Usually T (F i) a) :
    Usually T (fun ω => ∀ i, F i ω) (Fintype.card ι * a) := by
  simpa only [sum_const,card_univ,nsmul_eq_mul] using Usually.univ h

theorem Usually.band {R : ℕ} {F : Index R → W → Prop} (ha : 0 ≤ a)
    (h : ∀ z, Usually T (F z) (a * Index.width z ^ 3)) :
    Usually T (fun ω => ∀ z, F z ω) (a*128) :=
  (Usually.univ h).mono (by rw [← mul_sum];exact mul_le_mul_of_nonneg_left (Index.sum_width _) ha)

/-- A fixed moment suffices for all the marked union bounds. -/
theorem Usually.markov {X : W → ℝ} {y : ℝ} (hb : 0 < b) (hy : 0 ≤ y)
    (h : T.moment 2000 X ≤ b*y) :
    Usually T (fun ω => X ω ≤ b) (y ^ (2000:ℕ)) := by
  have h₁ := (T.moment_le_iff (by norm_num : (0:ℝ) < 2000) (mul_nonneg hb.le hy)).mp h
  have h₂ : (2000:ℝ) = ((2000:ℕ):ℝ) := by norm_num
  rw [h₂,Real.rpow_natCast,mul_pow] at h₁
  unfold Usually
  refine le_of_mul_le_mul_left (le_trans ?_ h₁) (pow_pos hb _)
  rw [← T.mean_mul]
  refine Tree.mean_mono fun ω => ?_
  rw [Real.rpow_natCast]
  by_cases hω : X ω ≤ b
  · simp [miss,hω]
  rw [miss,ite_eq_right hω,mul_one]
  exact pow_le_pow_left₀ hb.le ((not_le.mp hω).le.trans (le_abs_self _)) _

theorem Usually.marked {X : W → ℝ} {y u : ℝ} (hb : 0 < b) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : u ≤ 1) (h : T.moment 2000 X ≤ b * (y * u^(1/500:ℝ))) :
    Usually T (fun ω => X ω ≤ b) (y ^ (2000:ℕ) * u ^ 3) := by
  refine (Usually.markov hb (by positivity) h).mono ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast,← Real.rpow_mul hu,show (1/500:ℝ)*((2000:ℕ):ℝ) = 4 by norm_num,
    Real.rpow_ofNat]
  exact pow_le_pow_of_le_one hu hv (by norm_num)

variable {n : Type} [Fintype n] {H : ℕ} {M : ℕ → W → n → ℝ}

theorem Closed.maximal (h : Closed T H M) (hb : T.moment 2000 (fun ω => size (M H ω)) ≤ b) :
    ∃ Y : W → ℝ, T.moment 2000 Y ≤ 2*b ∧ ∀ k ≤ H, ∀ ω, size (M k ω) ≤ Y ω := by
  let X (k : ℕ) := T.cond k fun ω => size (M H ω)
  have hx (k ω) : 0 ≤ X k ω := Tree.cond_nonneg (fun _ => size_nonneg _) ω
  have hm (k ω) : X k ω ≤ T.cond k (X (k+1)) ω :=
    (congrFun (T.cond_cond k.le_succ (fun ω => size (M H ω))) ω).symm.le
  have hd := Tree.moment_maximal_le (by norm_num : (1:ℝ) < 2000) hx
    (fun k => T.known_cond k _) hm H
  refine ⟨Tree.maximal X H,hd.trans ?_,fun k hk ω => ?_⟩
  · have he : X H = fun ω => size (M H ω) := Tree.cond_of_known ((h.known H le_rfl).comp size)
    rw [he]
    exact mul_le_mul (by norm_num) hb (T.moment_nonneg _ _) zero_le_two
  refine le_trans ?_ (Tree.le_maximal X hk ω)
  have he : M k ω = fun i => ∑ η, T.kernel k ω η * M H η i := by
    funext i
    rw [← h i k hk ω,T.cond_apply]
    rfl
  rw [he]
  unfold X
  rw [T.cond_apply]
  exact (size_sum univ (fun η i => T.kernel k ω η * M H η i)).trans_eq
    (sum_congr rfl fun η _ => size_const_mul (T.kernel_nonneg k ω η) (M H η))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
