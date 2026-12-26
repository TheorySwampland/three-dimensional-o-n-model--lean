module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Core

/-! Reading the high even moment as a directional estimate on the low corrected
means. One moment order works simultaneously in degrees one, two and three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset MeasureTheory Report Deficit.Subspace Table.Partition Filter

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {A C B s w : ℝ} {p : ℤ} {R r b m K l : ℕ} {D : Finset Site}
  {P : Protocol ↥D K} {ξ : Record K} {h : SpinConfiguration N → ℝ}
  {ζ : Record K → SpinConfiguration N → ℝ} {V : Type} [Fintype V]

omit [Fintype V] in
theorem tame_shifted {Q : V → SpinConfiguration N → ℝ} {E : (SpinConfiguration N → ℝ) → ℝ}
    {u : V → ℝ} (h : ∀ x, Continuous (Q x)) (x : Fin b → V) :
    Tame (shifted E Q u x) := by
  refine tame (continuous_bound ?_)
  unfold shifted Tensor.corrected
  exact continuous_finsetSum _ fun _ _ => (continuous_finsetProd _ fun a _ =>
    (h (x a)).sub continuous_const).mul_const _

theorem dense_test (hq : Regular (signal i j D) ν.toMeasure)
    (hd : Density P (signal i j D) ν.toMeasure l ξ ζ h)
    {L : (Fin b → V) → ℝ} {Z : (Fin b → V) → SpinConfiguration N → ℝ}
    (hZ : ∀ x, Tame (Z x)) (n : ℕ) :
    |∑ x, L x * denseMean P (signal i j D) ν.toMeasure l ξ h (Z x)| ^ (2*n) ≤
      16 * |passing P (signal i j D) ν.toMeasure l ξ ζ
        (fun σ => directional L Z σ ^ (2*n))| := by
  have h₁ := dense_jensen hd hq (tame_directional (L := L) hZ) n
  have h₂ := dense_compare hd hq (Screen.tame_pow (tame_directional (L := L) hZ) (2*n))
    (fun σ => (even_two_mul n).pow_nonneg _)
  have he : denseMean P (signal i j D) ν.toMeasure l ξ h (directional L Z) =
      ∑ x, L x * denseMean P (signal i j D) ν.toMeasure l ξ h (Z x) := by
    unfold directional
    rw [dense_sum hd hq univ (fun x => (Screen.tame_const _).mul (hZ x))]
    exact sum_congr rfl fun _ _ => dense_smul _ _
  rw [he] at h₁
  exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

theorem overhead :
    ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → r ≤ 4*m → ∀ b : ℕ,
      16 * (384^m * (r:ℝ)^(slope b*m+0.002*r)) ≤
        ((r:ℝ)^(slope b+0.02))^m := by
  filter_upwards [eventually_ge_atTop 1, Screen.late_power 6144
    (by norm_num : (0:ℝ) < 0.01)] with r hr h m hm hm' b
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have ht : (r:ℝ) ≤ 4*m := by exact_mod_cast hm'
  rw [Real.rpow_zero,mul_one] at h
  have h₁ : 16 * (384:ℝ)^m ≤ ((r:ℝ)^(0.01:ℝ))^m := by
    refine le_trans (b := (16:ℝ)^m * 384^m)
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity :
    0 ≤ (r:ℝ)^(slope b*m+0.002*r))).trans ?_
  rw [← Real.rpow_mul_natCast hr₀.le,← Real.rpow_add hr₀,← Real.rpow_mul_natCast hr₀.le]
  exact Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith [Nat.cast_nonneg (α := ℝ) m])


/-- Estimate (9) for a shifted table on a common set of positions. -/
def Tested {Ω : Type} (r : ℕ) (E₀ E H : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) : Prop :=
  ∀ b : ℕ, ∀ L : (Fin b → V) → ℝ, Direction r L →
    |∑ x, L x * H (shifted E₀ Q (fun y => E (Q y)) x)| ≤ (r:ℝ)^(slope b+0.02)

theorem passing_mass (hq : Regular (signal i j D) ν.toMeasure) (hζ : Weight ζ) :
    |passing P (signal i j D) ν.toMeasure l ξ ζ (fun _ => 1)| ≤ 1 := by
  simp only [passing,mul_one,abs_of_nonneg (P.cond_nonneg hq hζ.nonneg)]
  exact P.cond_le hq (fun η => (hζ.tame_test η).integrable) hζ.le_one

theorem tested :
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {i j : Fin N} {A C B s w : ℝ} {p : ℤ} {R K l : ℕ} {P : Protocol ↥(slab s w R) K}
      {ξ : Record K} {h : SpinConfiguration N → ℝ} {ζ : Record K → SpinConfiguration N → ℝ},
    Setting β ν i j → 1 ≤ unit i j ν R → Region s w A R r p → Prior i j ν A C R r →
    Weight ζ → Density P (signal i j _) ν.toMeasure l ξ ζ h →
      let E := after P (signal i j _) ν.toMeasure l ξ
      let F := passing P (signal i j _) ν.toMeasure l ξ ζ
      let H := denseMean P (signal i j _) ν.toMeasure l ξ h
      Projected i j ν A R r p B E F →
      Tested r (state ν.toMeasure) E H (scaled i j ν R (core (slab s w R) A R r p)) := by
  filter_upwards [overhead] with r ho
  intro N β ν i j A C B s w p R K l P ξ h ζ hset hY hh hz hζ hd E F H hp b L hL
  let D := core (slab s w R) A R r p
  let Q := scaled i j ν R D
  let u (x) := E (Q x)
  let m := 2*(r/6)
  have hq := (Screen.signal_bounded hset (slab s w R)).regular ν.toMeasure
  have hF : LinearOn F Q := fun I x => passing_linear (P := P) (l := l) (ξ := ξ) hset hY hζ I (fun a => (x a).val)
  have ht (x : Fin b → ↥D) : Tame (shifted (state ν.toMeasure) Q u x) :=
    tame_shifted (E := state ν.toMeasure) (Q := Q) (u := u)
      (fun a => Mirror.signal_continuous i j ν R a.val) x
  have hm : r ≤ 4*m := by unfold m; have := hh.large; omega
  have hm' : m*b ≤ r := (Nat.mul_le_mul_left _ hL.high).trans (by unfold m; omega)
  have hm₁ : 1 ≤ m := by have := hh.large; omega
  have hK := core_mixed hset hh hz hm'
  have hm₀ : |F (fun _ => 1)| ≤ 1 := passing_mass (P := P) (l := l) (ξ := ξ) hq hζ
  have hv := core_vector hh hm' hp hm₀
  have h₁ := passing_moment (P := P) (l := l) (ξ := ξ) (u := u) (E := state ν.toMeasure)
    (Q := Q) hq hζ hF ht hh.order hm hm' hL hK hv
  have h₂ := dense_test (L := L) hq hd ht (r/6)
  exact le_of_pow_le_pow_left₀ (show m ≠ 0 by omega) (by positivity)
    (h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 16)).trans
      (ho m hm₁ hm b)))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
