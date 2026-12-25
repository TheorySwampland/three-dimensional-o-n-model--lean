module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Step
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find

/-! The counting functions of xy/endpoint.md (5). Indices which are not
records of the loss, and indices with a non-negligible cumulant, are both
paid by the loss. A chain of good indices then controls the sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar

open Filter Finset QuantumFieldTheory.SpinField.NonGaussian.Budget
open QuantumFieldTheory.SpinField.NonGaussian.ArmLoss

open Classical in
/-- The number of indices up to `n` which are not records of the loss. -/
def miss (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), if IsRecord (fun i => 2 * i - D i) 1 j then 0 else 1

/-- The number of indices up to `n` with a cumulant above `ζ` two steps later. -/
def heavy (e : ℕ → ℝ) (ζ : ℝ) (n : ℕ) : ℝ :=
  ∑ w ∈ range (n + 1), if ζ < e (w + 2) then 1 else 0

variable {x D e : ℕ → ℝ} {ζ δ : ℝ}

theorem miss_mono (D : ℕ → ℝ) : Monotone (miss D) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [miss, miss, sum_range_succ _ (n + 1)]
  split_ifs <;> linarith only

theorem miss_nonneg (D : ℕ → ℝ) (n : ℕ) : 0 ≤ miss D n :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem heavy_mono (e : ℕ → ℝ) (ζ : ℝ) : Monotone (heavy e ζ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [heavy, heavy, sum_range_succ _ (n + 1)]
  split_ifs <;> linarith only

theorem heavy_lt {u v : ℕ} (huv : u < v) (h : ζ < e (v + 2)) :
    heavy e ζ u + 1 ≤ heavy e ζ v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt huv)
  have hs : heavy e ζ (n + 1) = heavy e ζ n + 1 := by
    rw [heavy, sum_range_succ, ite_eq_left h, heavy]
  exact (add_le_add_left (heavy_mono e ζ (Nat.lt_succ_iff.mp huv)) 1).trans hs.ge

/-- Indices which are not records are paid by the loss. -/
theorem IsLoss.miss_le (h : IsLoss x D e) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ n : ℕ, miss D n ≤ D n + ε * n + K := by
  obtain ⟨K, hK⟩ := bound_of_step
    (f := fun n : ℕ => peak (fun i => 2 * i - D i) 1 n + miss D n - (1 + ε) * n) (by
      filter_upwards [h.drift ε hε] with n hd
      have hp := le_peak (fun i => 2 * i - D i) 1 (le_refl n)
      have hs : miss D (n + 1) = miss D n + _ := sum_range_succ _ (n + 1)
      rw [hs, Nat.cast_succ]
      rcases peak_succ (fun i => 2 * i - D i) 1 n with he | ⟨hr, he⟩
      · rw [he]
        split_ifs <;> linarith only [hε]
      · rw [ite_eq_left hr, he]
        push_cast at hp ⊢
        linarith only [hp, hd])
  refine ⟨K, fun n => ?_⟩
  linarith only [hK n, le_peak (fun i => 2 * i - D i) 1 (le_refl n)]

/-- Indices with a non-negligible cumulant are paid by the loss. -/
theorem IsLoss.heavy_le (h : IsLoss x D e) (hm : Monotone x) (hζ : 0 < ζ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε →
      ∃ K : ℝ, ∀ n : ℕ, r * heavy e ζ n ≤ D n + ε * n + K := by
  obtain ⟨r, hr, hg⟩ := h.gain ζ hζ
  obtain ⟨A, hA⟩ := h.close
  refine ⟨r, hr, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := bound_of_step
    (f := fun n : ℕ => r * heavy e ζ n - D (n + 3) - ε * n) (by
      filter_upwards [(tendsto_add_atTop_nat 3).eventually hg,
        (tendsto_add_atTop_nat 3).eventually (h.drift ε hε)] with n h₁ h₂
      have hs : heavy e ζ (n + 1) = heavy e ζ n + _ := sum_range_succ _ (n + 1)
      rw [hs, Nat.cast_succ]
      rw [show n + 1 + 3 = n + 3 + 1 by omega, show n + 1 + 2 = n + 3 by omega]
      split_ifs with hc
      · linarith only [h₁ hc.le, hε]
      · linarith only [h₂])
  refine ⟨K + 6 + 2 * A, fun n => ?_⟩
  have h₁ := (abs_le.mp (hA (n + 3))).2
  push_cast at h₁
  linarith only [hK n, h₁, (abs_le.mp (hA n)).1, hm (Nat.le_add_right n 3)]

/-- An interval without good indices has few records of the loss. -/
theorem IsLoss.gap (h : IsLoss x D e) (hδ : δ ≤ 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u w : ℕ, u ≤ w → (∀ k, u < k → k ≤ w → ¬ Good x δ k) →
      (w : ℝ) - u - K ≤ miss D w - miss D u := by
  obtain ⟨A, hA⟩ := h.close
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  refine ⟨4 * A, by linarith only [hA0], fun u w huw => ?_⟩
  suffices hs : (∀ k, u < k → k ≤ w → ¬ Good x δ k) →
      x w - x u ≤ 1 / 2 * ((w : ℝ) - u) ∧ (w : ℝ) - u - 4 * A ≤ miss D w - miss D u from
    fun hk => (hs hk).2
  induction w, huw using Nat.le_induction with
  | base =>
    intro _
    constructor <;> linarith only [hA0]
  | succ w huw hi =>
    intro hk
    obtain ⟨h₁, h₂⟩ := hi fun k hk₁ hk₂ => hk k hk₁ (hk₂.trans (Nat.le_succ w))
    have hx : x (w + 1) < x w + δ := by
      by_contra! hc
      exact hk (w + 1) (Nat.lt_succ_of_le huw) le_rfl ⟨Nat.succ_pos w, hc⟩
    have hs : miss D (w + 1) = miss D w + _ := sum_range_succ _ (w + 1)
    have hl : x (w + 1) - x u ≤ 1 / 2 * (((w + 1 : ℕ) : ℝ) - u) := by
      rw [Nat.cast_succ]
      linarith only [h₁, hx, hδ]
    refine ⟨hl, ?_⟩
    by_cases hr : IsRecord (fun i => 2 * i - D i) 1 (w + 1)
    · have h₃ := hr u (huw.trans (Nat.le_succ w))
      dsimp only at h₃
      linarith only [h₃, hl, (abs_le.mp (hA (w + 1))).2, (abs_le.mp (hA (w + 1))).1,
        (abs_le.mp (hA u)).1, (abs_le.mp (hA u)).2, miss_mono D (huw.trans (Nat.le_succ w))]
    · rw [hs, ite_eq_right hr, Nat.cast_succ]
      linarith only [h₂]

/-- The last index with a given property. -/
theorem exists_last {G : ℕ → Prop} {i n : ℕ} (hi : G i) (hin : i ≤ n) :
    ∃ g, i ≤ g ∧ g ≤ n ∧ G g ∧ ∀ k, g < k → k ≤ n → ¬ G k := by
  classical
  exact ⟨Nat.findGreatest G n, Nat.le_findGreatest hin hi, Nat.findGreatest_le n,
    Nat.findGreatest_spec hin hi, fun _ => Nat.findGreatest_is_greatest⟩

/-- The potential along good indices. Short steps are free up to the density
`q` and the exceptional indices, and long steps are paid by the gaps. -/
theorem chain {G H : ℕ → Prop} {b A E : ℕ → ℝ} {B m i : ℕ} {C K q : ℝ}
    (hA : Monotone A) (hE : Monotone E) (hC : 0 ≤ C) (hq : 0 ≤ q) (hqm : q * m = 4 * C)
    (hK : 8 * K ≤ m) (hm : 0 < m) (hEH : ∀ u v, u < v → H v → E u + 1 ≤ E v)
    (hgap : ∀ u w : ℕ, u ≤ w → (∀ k, u < k → k ≤ w → ¬ G k) → (w : ℝ) - u - K ≤ A w - A u)
    (hfar : ∀ u v : ℕ, u < v → G v → b u - ((v : ℝ) - u) - 2 * C ≤ b v)
    (hnear : ∀ u v : ℕ, B ≤ u → u < v → v ≤ u + 2 * m → G v → ¬ H v → b u - 2 * C ≤ b v)
    (hB : B ≤ i) (hi : G i) (v : ℕ) (hiv : i ≤ v) (hv : G v) :
    b i + (q * i + 4 * A i + 2 * m * E i) - (2 * m + 2 * C) ≤
      b v + (q * v + 4 * A v + 2 * m * E v) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  have hcost : ∀ u, u ≤ v → q * u ≤ q * v ∧ A u ≤ A v ∧ 2 * m * E u ≤ 2 * m * E v :=
    fun u hu => ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hq, hA hu,
      mul_le_mul_of_nonneg_left (hE hu) (by linarith only [hm0])⟩
  rcases hiv.eq_or_lt with rfl | hlt
  · linarith only [hm0, hC]
  by_cases hs : v ≤ i + 2 * m
  · have hs' : (v : ℝ) ≤ i + 2 * m := by exact_mod_cast hs
    obtain ⟨h₁, h₂, h₃⟩ := hcost i hiv
    linarith only [hfar i v hlt hv, hs', h₁, h₂, h₃]
  by_cases hu : ∃ u, G u ∧ u + m ≤ v ∧ v ≤ u + 2 * m
  · obtain ⟨u, hGu, h₁, h₂⟩ := hu
    have huv : u < v := by omega
    have hr := ih u huv (by omega) hGu
    have h₁' : (u : ℝ) + m ≤ v := by exact_mod_cast h₁
    have h₂' : (v : ℝ) ≤ u + 2 * m := by exact_mod_cast h₂
    have hd := mul_le_mul_of_nonneg_left h₁' hq
    obtain ⟨_, h₃, h₄⟩ := hcost u huv.le
    by_cases hH : H v
    · have h₅ := mul_le_mul_of_nonneg_left (hEH u v huv hH)
        (by linarith only [hm0] : 0 ≤ 2 * (m : ℝ))
      linarith only [hr, hd, hqm, hC, h₃, h₅, hfar u v huv hv, h₂']
    · linarith only [hr, hd, hqm, hC, h₃, h₄, hnear u v (by omega) huv h₂ hv hH]
  · obtain ⟨g, hig, hgn, hGg, hg⟩ := exists_last hi (show i ≤ v - 2 * m - 1 by omega)
    have hgv : g < v := by omega
    have hgap' := hgap g (v - m) (by omega) fun k hk₁ hk₂ hGk => by
      by_cases hk : k ≤ v - 2 * m - 1
      · exact hg k hk₁ hk hGk
      · exact hu ⟨k, hGk, by omega, by omega⟩
    rw [Nat.cast_sub (by omega)] at hgap'
    have hd : (g : ℝ) + 2 * m ≤ v := by exact_mod_cast (show g + 2 * m ≤ v by omega)
    have hd' := mul_le_mul_of_nonneg_left hd hq
    obtain ⟨_, _, h₄⟩ := hcost g hgv.le
    linarith only [ih g hgv hig hGg, hfar g v hgv hv, hgap', hd, hd', hqm, hC, hK, hm0, h₄,
      hA (Nat.sub_le v m)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar
end
